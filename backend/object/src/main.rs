//! Turns the text that the compiler writes into an object file, with Cranelift.
//!
//! ```text
//! function local NAME        one line for each function; its number is its place in this list
//! function import NAME
//! function export NAME
//! data NAME HEX              the bytes; writable, since every object has a count
//! code NAME HEX NUMBER       the same, and behind it the address of a function
//! linked NAME HEX P:N:B ...  the same as data, and at byte P stands the address of data N, B bytes behind its beginning
//! zero NAME SIZE             writable, starts as zeros
//! code
//! function u0:3(i64) -> i64 tail { ... }     Cranelift's own text form, u0:N is function N, u1:N data N
//! ```

use cranelift_codegen::ir::{Function, Signature, UserFuncName};
use cranelift_codegen::isa::CallConv;
use cranelift_codegen::settings::{self, Configurable};
use cranelift_codegen::{Context, isa};
use cranelift_module::{DataDescription, DataId, FuncId, Linkage, Module, ModuleReloc};
use cranelift_object::{ObjectBuilder, ObjectModule};
use std::error::Error;

mod kept;
mod memory;
mod reader;

#[global_allocator]
static MEMORY: memory::Memory = memory::Memory::new();

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let result = match &args[..] {
        [_, compare, input] if compare == "--compare" => compare_readers(input),
        [_, input, output] => translate(input, output, None),
        [_, input, output, folder] => translate(input, output, kept::Store::open(folder)),
        _ => {
            eprintln!("usage: tessera-object INPUT OUTPUT [FOLDER], or tessera-object --compare INPUT");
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

/// The text of each function. Names stand in front of them, and empty lines.
fn functions(code: &str) -> impl Iterator<Item = &str> {
    let mut rest = code;
    std::iter::from_fn(move || {
        while rest.starts_with([';', '\n']) {
            rest = rest.split_once('\n').map_or("", |(_, rest)| rest);
        }
        let end = rest.find("\n}\n").map_or(rest.len(), |end| end + 3);
        let (one, others) = rest.split_at(end);
        rest = others;
        (!one.is_empty()).then_some(one)
    })
}

/// `store`: where machine code is kept for the next time. The object is the same with and without it.
fn translate(input: &str, output: &str, mut store: Option<kept::Store>) -> Result<(), Box<dyn Error>> {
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
            ["linked", name, hex, ref links @ ..] => {
                let id = module.declare_data(name, Linkage::Local, true, false)?;
                let mut data = DataDescription::new();
                data.define(bytes(hex)?.into_boxed_slice());
                data.set_align(8);
                for link in links {
                    let numbers = link.split(':').map(str::parse).collect::<Result<Vec<u32>, _>>()?;
                    let &[place, number, behind] = &numbers[..] else { return Err(format!("unknown line: {line}").into()) };
                    let other = module.declare_data_in_data(DataId::from_u32(number), &mut data);
                    data.write_data_addr(place, other, behind.into());
                }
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
    let mut count = 0;
    for text in functions(code) {
        count += 1;
        let key = store.as_ref().and_then(|store| store.key(text));
        // The first name in the text is that of the function itself.
        if let (Some(store), Some((key, names))) = (&mut store, &key)
            && let Some(kept) = store.find(*key)
            && let Some(relocs) = kept.relocs(names)
        {
            module.define_function_bytes(FuncId::from_u32(names[0].1), kept.align, &kept.code, &relocs)?;
            continue;
        }
        let found = reader::Reader::new(text).next().and_then(|(_, found)| found);
        // The tests have to hear of what only Cranelift can read, also the next time.
        let key = key.filter(|_| found.is_some());
        for function in read(text, found)? {
            let UserFuncName::User(name) = &function.name else {
                return Err(format!("a function needs a number: {}", function.name).into());
            };
            let id = FuncId::from_u32(name.index);
            context.func = function;
            cranelift_codegen::verify_function(&context.func, module.isa()).map_err(|error| format!("{error:?}\n{}", context.func.display()))?;
            if let Err(error) = module.define_function(id, &mut context) {
                return Err(format!("{error:?}\n{}", context.func.display()).into());
            }
            if let (Some(store), Some((key, names)), Some(made)) = (&mut store, &key, context.compiled_code()) {
                let relocs: Vec<_> = made.buffer.relocs().iter().map(|reloc| ModuleReloc::from_mach_reloc(reloc, &context.func, id)).collect();
                if let Some(kept) = kept::Kept::new(made.buffer.min_alignment.into(), made.buffer.data(), &relocs, names) {
                    store.add(*key, kept);
                }
            }
            module.clear_context(&mut context);
        }
    }
    std::fs::write(output, module.finish().emit()?)?;
    if let Some(store) = store {
        if std::env::var_os("TESSERA_KEPT_CODE_SAYS").is_some() {
            eprintln!("{} of {count} functions were kept", store.found);
        }
        store.save();
    }
    Ok(())
}
