//! Reads the lines that `src/clif.ml` writes. `cranelift_reader` takes a third of the time of the whole object writer, since it is made
//! for tests of Cranelift: it keeps a table of all places and collects comments.
//!
//! This one knows only what clif.ml writes. It gives None for a function with anything else, and then `cranelift_reader` reads it: a new
//! instruction needs nothing here, it is only slower. The tests set TESSERA_OWN_READER=1, and then it is a mistake. What a function
//! means is checked behind both, by the verifier. `tessera-object --compare FILE` reads everything with both.

use cranelift_codegen::entity::EntityRef;
use cranelift_codegen::ir::immediates::{Ieee64, Imm64, Offset32};
use cranelift_codegen::ir::{
    AbiParam, Block, BlockArg, BlockCall, ExtFuncData, ExternalName, FuncRef, Function, GlobalValue, GlobalValueData, InstructionData, MemFlags, MemFlagsData,
    Opcode, SigRef, Signature, StackSlot, StackSlotData, StackSlotKind, TrapCode, Type, UserExternalName, UserFuncName, Value, ValueList, types,
};
use cranelift_codegen::isa::CallConv;

pub struct Reader<'a> {
    text: &'a str,
    at: usize,
}

impl<'a> Reader<'a> {
    pub fn new(text: &'a str) -> Self {
        Reader { text, at: 0 }
    }

    fn rest(&self) -> &'a [u8] {
        &self.text.as_bytes()[self.at..]
    }

    fn has(&mut self, word: &str) -> bool {
        let found = self.rest().starts_with(word.as_bytes());
        if found {
            self.at += word.len();
        }
        found
    }

    fn need(&mut self, word: &str) -> Option<()> {
        self.has(word).then_some(())
    }

    /// Without a sign.
    fn number(&mut self) -> Option<u64> {
        let digits = self.rest().iter().take_while(|c| c.is_ascii_digit()).count();
        let number = self.text[self.at..self.at + digits].parse().ok()?;
        self.at += digits;
        Some(number)
    }

    fn index(&mut self) -> Option<u32> {
        // Cranelift keeps the largest one for itself.
        u32::try_from(self.number()?).ok().filter(|n| *n < u32::MAX)
    }

    fn signed(&mut self) -> Option<i64> {
        let below = self.has("-");
        let size = i128::from(self.number()?);
        i64::try_from(if below { -size } else { size }).ok()
    }

    /// The name of an instruction or a condition.
    fn word(&mut self) -> &'a str {
        let from = self.at;
        self.at += self.rest().iter().take_while(|c| c.is_ascii_alphanumeric() || **c == b'_').count();
        &self.text[from..self.at]
    }

    fn value(&mut self) -> Option<Value> {
        self.need("v")?;
        self.index().map(Value::from_u32)
    }

    fn two(&mut self) -> Option<[Value; 2]> {
        let a = self.value()?;
        self.need(", ")?;
        Some([a, self.value()?])
    }

    /// Behind the bracket that opens, up to and with the one that closes.
    fn list<T>(&mut self, one: impl Fn(&mut Self) -> Option<T>) -> Option<Vec<T>> {
        let mut found = Vec::new();
        if self.has(")") {
            return Some(found);
        }
        loop {
            found.push(one(self)?);
            if self.has(")") {
                return Some(found);
            }
            self.need(", ")?;
        }
    }

    fn typ(&mut self) -> Option<Type> {
        match self.word() {
            "i64" => Some(types::I64),
            "i32" => Some(types::I32),
            "f64" => Some(types::F64),
            _ => None,
        }
    }

    /// `(i64, i64) -> i64 tail`, or several results: `-> i64, i64 tail`
    fn signature(&mut self) -> Option<Signature> {
        self.need("(")?;
        let params = self.list(Self::typ)?;
        self.need(" -> ")?;
        let mut results = vec![self.typ()?];
        while self.has(", ") {
            results.push(self.typ()?);
        }
        self.need(" ")?;
        let convention = match self.word() {
            "tail" => CallConv::Tail,
            "system_v" => CallConv::SystemV,
            _ => return None,
        };
        let mut signature = Signature::new(convention);
        signature.params.extend(params.into_iter().map(AbiParam::new));
        signature.returns.extend(results.into_iter().map(AbiParam::new));
        Some(signature)
    }

    /// `u0:12`
    fn name(&mut self) -> Option<UserExternalName> {
        self.need("u")?;
        let namespace = self.index()?;
        self.need(":")?;
        Some(UserExternalName { namespace, index: self.index()? })
    }

    fn block(&mut self) -> Option<Block> {
        self.need("block")?;
        self.index().map(Block::from_u32)
    }

    fn target(&mut self, f: &mut Function) -> Option<BlockCall> {
        let block = self.block()?;
        let values = if self.has("(") { self.list(Self::value)? } else { Vec::new() };
        Some(BlockCall::new(block, values.into_iter().map(BlockArg::Value), &mut f.dfg.value_lists))
    }

    fn offset(&mut self) -> Option<Offset32> {
        let n = if self.has("+") {
            self.number()?.try_into().ok()?
        } else if self.rest().starts_with(b"-") {
            self.signed()?
        } else {
            0
        };
        Some(Offset32::new(n.try_into().ok()?))
    }

    /// The next function, or None: the caller then reads it from where this one began.
    pub fn function(&mut self) -> Option<Function> {
        self.need("function ")?;
        let name = self.name()?;
        let signature = self.signature()?;
        self.need(" {\n")?;
        let mut f = Function::with_name_signature(UserFuncName::User(name), signature);
        self.declarations(&mut f)?;
        let flags = f.dfg.mem_flags.insert(MemFlagsData::new().with_notrap().with_aligned(true)).ok()?;
        let mut last = 0;
        while !self.has("}\n") {
            self.basic_block(&mut f, flags, &mut last)?;
        }
        // Each value has to be there, also those that stood somewhere before the line that makes them.
        let all = f.dfg.num_values();
        (last <= all && (0..all).all(|i| f.dfg.value_is_valid_for_parser(Value::new(i)))).then_some(f)
    }

    fn declarations(&mut self, f: &mut Function) -> Option<()> {
        while self.has("    ") {
            // The numbers of each kind count up from 0.
            let number = |reader: &mut Self, next: usize| {
                let right = reader.index()? as usize == next && reader.has(" = ");
                right.then_some(())
            };
            if self.has("sig") {
                number(self, f.dfg.signatures.len())?;
                let signature = self.signature()?;
                f.import_signature(signature);
            } else if self.has("fn") {
                number(self, f.dfg.ext_funcs.len())?;
                self.need("colocated ")?;
                let name = self.name()?;
                self.need(" sig")?;
                let signature = SigRef::from_u32(self.index()?);
                f.dfg.signatures.get(signature)?;
                let name = ExternalName::user(f.declare_imported_user_function(name));
                f.import_function(ExtFuncData { name, signature, colocated: true, patchable: false });
            } else if self.has("gv") {
                number(self, f.global_values.len())?;
                self.need("symbol colocated ")?;
                let name = self.name()?;
                let name = ExternalName::user(f.declare_imported_user_function(name));
                let offset = Imm64::new(if self.has("+") { self.index()?.into() } else { 0 });
                f.create_global_value(GlobalValueData::Symbol { name, offset, colocated: true, tls: false });
            } else if self.has("ss") {
                number(self, f.sized_stack_slots.len())?;
                self.need("explicit_slot ")?;
                let size = self.index()?;
                self.need(", align = 8")?;
                f.create_sized_stack_slot(StackSlotData::new(StackSlotKind::ExplicitSlot, size, 3));
            } else {
                return None;
            }
            self.need("\n")?;
        }
        Some(())
    }

    /// Its line and all instructions in it.
    fn basic_block(&mut self, f: &mut Function, flags: MemFlags, last: &mut usize) -> Option<()> {
        let block = self.block()?;
        // A number far too large for this text is no block.
        if block.index() > self.text.len() || f.layout.is_block_inserted(block) {
            return None;
        }
        while f.dfg.num_blocks() <= block.index() {
            f.dfg.make_block();
        }
        f.layout.append_block(block);
        if self.has("(") {
            for (value, typ) in self.list(|reader| {
                let value = reader.value()?;
                reader.need(": ")?;
                Some((value, reader.typ()?))
            })? {
                self.room(f, value)?;
                f.dfg.append_block_param_for_parser(block, typ, value);
            }
        }
        if self.has(" cold") {
            f.layout.set_cold(block);
        }
        self.need(":\n")?;
        while self.has("    ") {
            self.instruction(f, block, flags, last)?;
            self.need("\n")?;
        }
        Some(())
    }

    /// A place for a value that nothing has made yet.
    fn room(&self, f: &mut Function, value: Value) -> Option<()> {
        if value.index() > self.text.len() {
            return None;
        }
        while f.dfg.num_values() <= value.index() {
            f.dfg.make_invalid_value_for_parser();
        }
        (!f.dfg.value_is_valid_for_parser(value)).then_some(())
    }

    fn instruction(&mut self, f: &mut Function, block: Block, flags: MemFlags, last: &mut usize) -> Option<()> {
        // As many as a function gives: `most` in src/flat.ml.
        let mut results = [Value::from_u32(0); 8];
        let mut count = 0;
        // No instruction of clif.ml begins with a v.
        if self.rest().starts_with(b"v") {
            loop {
                let value = self.value()?;
                if results[..count].contains(&value) {
                    return None;
                }
                *results.get_mut(count)? = value;
                count += 1;
                if !self.has(", ") {
                    break;
                }
            }
            self.need(" = ")?;
        }
        let word = self.word();
        // The type that stands behind the name, or INVALID.
        let typ = if self.has(".") { self.typ()? } else { types::INVALID };
        self.has(" ");
        // `of`: the operand that says of which type the instruction is, if no type stands there.
        let (data, of) = match word {
            "iconst" => {
                let n = self.signed()?;
                let bits = if typ == types::I32 { i64::from(i32::try_from(n).ok()? as u32) } else { n };
                (InstructionData::UnaryImm { opcode: Opcode::Iconst, imm: Imm64::new(bits) }, None)
            }
            "load" | "uload8" => {
                self.need("notrap aligned ")?;
                let opcode = if word == "load" { Opcode::Load } else { Opcode::Uload8 };
                let arg = self.value()?;
                (InstructionData::Load { opcode, arg, flags, offset: self.offset()? }, None)
            }
            "store" => {
                self.need("notrap aligned ")?;
                let args = self.two()?;
                (InstructionData::Store { opcode: Opcode::Store, args, flags, offset: self.offset()? }, Some(args[0]))
            }
            "icmp" | "fcmp" => {
                let cond = self.word();
                self.need(" ")?;
                let args = self.two()?;
                let data = if word == "icmp" {
                    InstructionData::IntCompare { opcode: Opcode::Icmp, args, cond: cond.parse().ok()? }
                } else {
                    InstructionData::FloatCompare { opcode: Opcode::Fcmp, args, cond: cond.parse().ok()? }
                };
                (data, Some(args[0]))
            }
            "iadd" | "isub" | "band" | "ushr" | "ishl" | "sdiv" | "srem" | "fadd" | "fsub" | "fmul" | "fdiv" | "sadd_overflow" | "ssub_overflow"
            | "smul_overflow" => {
                let opcode = match word {
                    "iadd" => Opcode::Iadd,
                    "isub" => Opcode::Isub,
                    "band" => Opcode::Band,
                    "ushr" => Opcode::Ushr,
                    "ishl" => Opcode::Ishl,
                    "sdiv" => Opcode::Sdiv,
                    "srem" => Opcode::Srem,
                    "fadd" => Opcode::Fadd,
                    "fsub" => Opcode::Fsub,
                    "fmul" => Opcode::Fmul,
                    "fdiv" => Opcode::Fdiv,
                    "sadd_overflow" => Opcode::SaddOverflow,
                    "ssub_overflow" => Opcode::SsubOverflow,
                    _ => Opcode::SmulOverflow,
                };
                let args = self.two()?;
                (InstructionData::Binary { opcode, args }, Some(args[0]))
            }
            "fneg" | "fabs" | "sqrt" => {
                let opcode = match word {
                    "fneg" => Opcode::Fneg,
                    "fabs" => Opcode::Fabs,
                    _ => Opcode::Sqrt,
                };
                let arg = self.value()?;
                (InstructionData::Unary { opcode, arg }, Some(arg))
            }
            "uextend" | "fcvt_from_sint" | "fcvt_to_sint_sat" => {
                let opcode = match word {
                    "uextend" => Opcode::Uextend,
                    "fcvt_from_sint" => Opcode::FcvtFromSint,
                    _ => Opcode::FcvtToSintSat,
                };
                (InstructionData::Unary { opcode, arg: self.value()? }, None)
            }
            "bitcast" => {
                let arg = self.value()?;
                let flags = f.dfg.mem_flags.insert(MemFlagsData::new()).ok()?;
                (InstructionData::LoadNoOffset { opcode: Opcode::Bitcast, flags, arg }, None)
            }
            "f64const" => {
                self.need("+Inf")?;
                (InstructionData::UnaryIeee64 { opcode: Opcode::F64const, imm: Ieee64::with_float(f64::INFINITY) }, None)
            }
            "symbol_value" => {
                self.need("gv")?;
                let global_value = GlobalValue::from_u32(self.index()?);
                f.global_values.get(global_value)?;
                (InstructionData::UnaryGlobalValue { opcode: Opcode::SymbolValue, global_value }, None)
            }
            "stack_addr" => {
                self.need("ss")?;
                let stack_slot = StackSlot::from_u32(self.index()?);
                f.sized_stack_slots.get(stack_slot)?;
                (InstructionData::StackAddr { opcode: Opcode::StackAddr, stack_slot, offset: Offset32::new(0) }, None)
            }
            "func_addr" => (InstructionData::FuncAddr { opcode: Opcode::FuncAddr, func_ref: self.callee(f)? }, None),
            "call" | "return_call" => {
                let func_ref = self.callee(f)?;
                self.need("(")?;
                let args = ValueList::from_iter(self.list(Self::value)?, &mut f.dfg.value_lists);
                let opcode = if word == "call" { Opcode::Call } else { Opcode::ReturnCall };
                (InstructionData::Call { opcode, args, func_ref }, None)
            }
            "call_indirect" | "return_call_indirect" => {
                self.need("sig")?;
                let sig_ref = SigRef::from_u32(self.index()?);
                f.dfg.signatures.get(sig_ref)?;
                self.need(", ")?;
                let callee = self.value()?;
                self.need("(")?;
                let all = std::iter::once(callee).chain(self.list(Self::value)?);
                let args = ValueList::from_iter(all, &mut f.dfg.value_lists);
                let opcode = if word == "call_indirect" { Opcode::CallIndirect } else { Opcode::ReturnCallIndirect };
                (InstructionData::CallIndirect { opcode, args, sig_ref }, Some(callee))
            }
            "jump" => (InstructionData::Jump { opcode: Opcode::Jump, destination: self.target(f)? }, None),
            "brif" => {
                let arg = self.value()?;
                self.need(", ")?;
                let yes = self.target(f)?;
                self.need(", ")?;
                (InstructionData::Brif { opcode: Opcode::Brif, arg, blocks: [yes, self.target(f)?] }, Some(arg))
            }
            "return" => {
                let mut values = vec![self.value()?];
                while self.has(", ") {
                    values.push(self.value()?);
                }
                let args = ValueList::from_slice(&values, &mut f.dfg.value_lists);
                (InstructionData::MultiAry { opcode: Opcode::Return, args }, None)
            }
            "trap" => {
                self.need("user")?;
                let code = TrapCode::user(self.index()?.try_into().ok()?)?;
                (InstructionData::Trap { opcode: Opcode::Trap, code }, None)
            }
            _ => return None,
        };
        // As `cranelift_reader` finds the type: what stands there, or that of an operand, which has to be known by then.
        let constraints = data.opcode().constraints();
        let typ = match of {
            Some(value) if constraints.use_typevar_operand() && typ == types::INVALID => {
                let is_known = value.index() < f.dfg.num_values() && f.dfg.value_is_valid_for_parser(value);
                is_known.then(|| f.dfg.value_type(value))?
            }
            _ => typ,
        };
        match constraints.ctrl_typeset() {
            Some(set) if !set.contains(typ) => return None,
            None if typ != types::INVALID => return None,
            _ => (),
        }
        let results = &results[..count];
        for value in results {
            self.room(f, *value)?;
        }
        let inst = f.dfg.make_inst(data);
        for value in f.dfg.inst_values(inst) {
            *last = (*last).max(value.index() + 1);
        }
        if f.dfg.make_inst_results_for_parser(inst, typ, results) != count {
            return None;
        }
        f.layout.append_inst(inst, block);
        Some(())
    }

    fn callee(&mut self, f: &Function) -> Option<FuncRef> {
        self.need("fn")?;
        let callee = FuncRef::from_u32(self.index()?);
        f.dfg.ext_funcs.get(callee)?;
        Some(callee)
    }

    /// The next function, with its text. Behind the last one: None.
    pub fn next(&mut self) -> Option<(&'a str, Option<Function>)> {
        // Names stand in front of them, and empty lines.
        while self.has("\n") || self.has(";") {
            if self.text.as_bytes()[self.at - 1] == b';' {
                self.at += self.rest().iter().take_while(|c| **c != b'\n').count();
            }
        }
        let from = self.at;
        if from == self.text.len() {
            return None;
        }
        let found = self.function();
        if found.is_none() {
            self.at = self.text[from..].find("\n}\n").map_or(self.text.len(), |end| from + end + 3);
        }
        Some((&self.text[from..self.at], found))
    }
}
