//! Turns the text that the compiler writes into an object file, with Cranelift.
//!
//! ```text
//! function local NAME        one line for each function; its number is its place in this list
//! function import NAME
//! function export NAME
//! data NAME HEX              the bytes, read-only
//! zero NAME SIZE             writable, starts as zeros
//! code
//! function u0:3(i64) -> i64 tail { ... }     Cranelift's own text form, u0:N is function N, u1:N data N
//! ```

use cranelift_codegen::ir::{Signature, UserFuncName};
use cranelift_codegen::isa::CallConv;
use cranelift_codegen::settings::{self, Configurable};
use cranelift_codegen::{Context, isa};
use cranelift_module::{DataDescription, FuncId, Linkage, Module};
use cranelift_object::{ObjectBuilder, ObjectModule};
use std::error::Error;

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let [_, input, output] = &args[..] else {
        eprintln!("usage: tessera-object INPUT OUTPUT");
        std::process::exit(2);
    };
    if let Err(error) = translate(input, output) {
        eprintln!("tessera-object: {error}");
        std::process::exit(1);
    }
}

fn translate(input: &str, output: &str) -> Result<(), Box<dyn Error>> {
    let text = std::fs::read_to_string(input)?;
    let (list, code) = text.split_once("\ncode\n").ok_or("the line 'code' is missing")?;

    let mut flags = settings::builder();
    for (name, value) in [
        ("opt_level", "speed"),
        ("is_pic", "true"),
        ("preserve_frame_pointers", "true"),
        ("enable_probestack", "false"),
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
                let bytes = (0..hex.len() / 2).map(|i| u8::from_str_radix(&hex[2 * i..2 * i + 2], 16));
                let id = module.declare_data(name, Linkage::Local, false, false)?;
                let mut data = DataDescription::new();
                data.define(bytes.collect::<Result<Vec<u8>, _>>()?.into_boxed_slice());
                data.set_align(8);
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

    let functions = cranelift_reader::parse_functions(code)?;
    let mut context = Context::new();
    for function in functions {
        let UserFuncName::User(name) = &function.name else {
            return Err(format!("a function needs a number: {}", function.name).into());
        };
        let id = FuncId::from_u32(name.index);
        context.func = function;
        if let Err(error) = module.define_function(id, &mut context) {
            return Err(format!("{error:?}\n{}", context.func.display()).into());
        }
        module.clear_context(&mut context);
    }
    std::fs::write(output, module.finish().emit()?)?;
    Ok(())
}
