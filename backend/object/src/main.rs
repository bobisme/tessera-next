//! Turns the text that the compiler writes into an object file, with Cranelift.
//!
//! ```text
//! function local NAME        one line for each function; its number is its place in this list
//! function import NAME
//! function export NAME
//! data NAME HEX              the bytes; writable, since every object has a count
//! code NAME HEX NUMBER       the same, and behind it the address of a function
//! zero NAME SIZE             writable, starts as zeros
//! code
//! function u0:3(i64) -> i64 tail { ... }     Cranelift's own text form, u0:N is function N, u1:N data N
//! ```

use cranelift_codegen::ir::{Function, Signature, UserFuncName};
use cranelift_codegen::isa::CallConv;
use cranelift_codegen::settings::{self, Configurable};
use cranelift_codegen::{Context, isa};
use cranelift_module::{DataDescription, FuncId, Linkage, Module};
use cranelift_object::{ObjectBuilder, ObjectModule};
use std::error::Error;

mod memory;
mod reader;

#[global_allocator]
static MEMORY: memory::Memory = memory::Memory::new();

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let result = match &args[..] {
        [_, compare, input] if compare == "--compare" => compare_readers(input),
        [_, input, output] => translate(input, output),
        _ => {
            eprintln!("usage: tessera-object INPUT OUTPUT, or tessera-object --compare INPUT");
            std::process::exit(2);
        }
    };
    if let Err(error) = result {
        eprintln!("tessera-object: {error}");
        std::process::exit(1);
    }
}

fn bytes(hex: &str) -> Result<Vec<u8>, std::num::ParseIntError> {
    (0..hex.len() / 2).map(|i| u8::from_str_radix(&hex[2 * i..2 * i + 2], 16)).collect()
}

/// With the reader for what clif.ml writes, or with that of Cranelift if something else stands there.
fn read(text: &str, found: Option<Function>) -> Result<Vec<Function>, Box<dyn Error>> {
    match found {
        Some(function) => Ok(vec![function]),
        // For the tests: nothing that clif.ml writes may take the slow way without a word.
        None if std::env::var("TESSERA_OWN_READER").is_ok_and(|on| on == "1") => Err(format!("reader.rs does not know something in here:\n{text}").into()),
        None => Ok(cranelift_reader::parse_functions(text)?),
    }
}

/// Do both readers find the same? Says how many functions there are, and how many of them only Cranelift can read.
fn compare_readers(input: &str) -> Result<(), Box<dyn Error>> {
    let text = std::fs::read_to_string(input)?;
    let (_, code) = text.split_once("\ncode\n").ok_or("the line 'code' is missing")?;
    let theirs = cranelift_reader::parse_functions(code)?;
    let (mut others, mut count) = (0, 0);
    let mut reader = reader::Reader::new(code);
    while let Some((text, found)) = reader.next() {
        let theirs = theirs.get(count).ok_or("more functions than Cranelift finds")?;
        count += 1;
        match found {
            Some(ours) if format!("{ours:?}") != format!("{theirs:?}") => return Err(format!("the readers differ:\n{text}\n{}", ours.display()).into()),
            Some(_) => (),
            None => others += 1,
        }
    }
    if count != theirs.len() {
        return Err("fewer functions than Cranelift finds".into());
    }
    println!("{count} functions, {others} of them only for Cranelift's own reader");
    Ok(())
}

fn translate(input: &str, output: &str) -> Result<(), Box<dyn Error>> {
    let text = std::fs::read_to_string(input)?;
    let (list, code) = text.split_once("\ncode\n").ok_or("the line 'code' is missing")?;

    let mut flags = settings::builder();
    for (name, value) in [
        ("opt_level", "speed"),
        ("is_pic", "true"),
        ("preserve_frame_pointers", "true"),
        // A frame of a page or more touches each page on its way down. Else one larger than the guard below the stack (runtime/src/lib.rs) jumps
        // over it, and writes into whatever memory lies there. In place, since there is no function to call for it.
        ("enable_probestack", "true"),
        ("probestack_strategy", "inline"),
        // It would look at each function again after every step of Cranelift: a third of the time. Below, once for what it gets.
        ("enable_verifier", "false"),
        // Functions start at multiples of 64, a line of the cache for code. Otherwise every edit moves the loops behind it to other places within
        // their lines, and one and the same loop takes up to 15 % more or less time: notes/measuring.md.
        ("log2_min_function_alignment", "6"),
    ] {
        flags.set(name, value)?;
    }
    let isa = isa::lookup_by_name("x86_64-unknown-linux-gnu")?.finish(settings::Flags::new(flags))?;
    let builder = ObjectBuilder::new(isa, "tessera", cranelift_module::default_libcall_names())?;
    let mut module = ObjectModule::new(builder);

    // Functions refer to each other by number, so the order here is the numbering.
    for line in list.lines() {
        let words: Vec<&str> = line.split(' ').collect();
        match words[..] {
            ["function", linkage, name] => {
                let linkage = match linkage {
                    "local" => Linkage::Local,
                    "import" => Linkage::Import,
                    "export" => Linkage::Export,
                    _ => return Err(format!("unknown kind of function: {line}").into()),
                };
                module.declare_function(name, linkage, &Signature::new(CallConv::SystemV))?;
            }
            ["data", name, hex] => {
                let id = module.declare_data(name, Linkage::Local, true, false)?;
                let mut data = DataDescription::new();
                data.define(bytes(hex)?.into_boxed_slice());
                data.set_align(8);
                module.define_data(id, &data)?;
            }
            ["code", name, hex, number] => {
                let id = module.declare_data(name, Linkage::Local, true, false)?;
                let mut data = DataDescription::new();
                let mut bytes = bytes(hex)?;
                let place = bytes.len() as u32;
                bytes.extend([0; 8]);
                data.define(bytes.into_boxed_slice());
                data.set_align(8);
                let function = module.declare_func_in_data(FuncId::from_u32(number.parse()?), &mut data);
                data.write_function_addr(place, function);
                module.define_data(id, &data)?;
            }
            ["zero", name, size] => {
                let id = module.declare_data(name, Linkage::Local, true, false)?;
                let mut data = DataDescription::new();
                data.define_zeroinit(size.parse()?);
                data.set_align(8);
                module.define_data(id, &data)?;
            }
            _ => return Err(format!("unknown line: {line}").into()),
        }
    }

    let mut context = Context::new();
    let mut reader = reader::Reader::new(code);
    let functions = std::iter::from_fn(|| reader.next().map(|(text, found)| read(text, found)));
    for function in functions.collect::<Result<Vec<_>, _>>()?.into_iter().flatten() {
        let UserFuncName::User(name) = &function.name else {
            return Err(format!("a function needs a number: {}", function.name).into());
        };
        let id = FuncId::from_u32(name.index);
        context.func = function;
        cranelift_codegen::verify_function(&context.func, module.isa()).map_err(|error| format!("{error:?}\n{}", context.func.display()))?;
        if let Err(error) = module.define_function(id, &mut context) {
            return Err(format!("{error:?}\n{}", context.func.display()).into());
        }
        module.clear_context(&mut context);
    }
    std::fs::write(output, module.finish().emit()?)?;
    Ok(())
}
