//! Parser for textual LLVM IR.
//!
//! It works on whole statements. A statement that cannot be read inside a
//! function becomes `Op::Unsupported`, so IR from a newer LLVM only affects the
//! functions that actually use the new syntax.

use crate::ir::*;
use crate::lexer::{Tok, Token, lex};
use std::collections::HashMap;

type Res<T> = Result<T, String>;

struct Cursor<'a> {
    toks: &'a [Token],
    pos: usize,
    regs: HashMap<String, Reg>,
    reg_names: Vec<String>,
    meta_ranges: &'a HashMap<String, Range>,
}

/// Splits tokens into statements: one line each, extended while brackets are open.
fn statements(toks: &[Token]) -> Vec<&[Token]> {
    let mut out = vec![];
    let mut start = 0;
    let mut depth = 0i32;
    for i in 0..toks.len() {
        match toks[i].tok {
            Tok::P('(' | '[' | '{') => depth += 1,
            Tok::P(')' | ']' | '}') => depth -= 1,
            _ => {}
        }
        // A `define` line ends in an open brace, and its body is split separately.
        let opens_body = depth == 1
            && toks[i].tok == Tok::P('{')
            && toks[start].tok == Tok::Word("define".into())
            && toks.get(i + 1).is_none_or(|n| n.line > toks[i].line);
        if opens_body {
            depth = 0;
        }
        let line_ends = toks.get(i + 1).is_none_or(|n| n.line > toks[i].line);
        if line_ends && depth <= 0 {
            depth = 0;
            out.push(&toks[start..=i]);
            start = i + 1;
        }
    }
    if start < toks.len() {
        out.push(&toks[start..]);
    }
    out
}

fn float_bits(w: &str) -> Option<u32> {
    Some(match w {
        "half" => 16,
        "float" => 32,
        "double" => 64,
        "x86_fp80" => 80,
        _ => return None,
    })
}

fn int_width(w: &str) -> Option<u32> {
    let n = w.strip_prefix('i')?;
    if n.is_empty() || !n.bytes().all(|c| c.is_ascii_digit()) { None } else { n.parse().ok() }
}

impl<'a> Cursor<'a> {
    fn new(toks: &'a [Token], meta_ranges: &'a HashMap<String, Range>) -> Self {
        Cursor { toks, pos: 0, regs: HashMap::new(), reg_names: vec![], meta_ranges }
    }
    fn peek(&self) -> Option<&'a Tok> {
        self.toks.get(self.pos).map(|t| &t.tok)
    }
    fn peek_at(&self, n: usize) -> Option<&'a Tok> {
        self.toks.get(self.pos + n).map(|t| &t.tok)
    }
    fn next(&mut self) -> Res<&'a Tok> {
        let t = self.peek().ok_or("unexpected end of statement")?;
        self.pos += 1;
        Ok(t)
    }
    fn is_p(&self, c: char) -> bool {
        self.peek() == Some(&Tok::P(c))
    }
    fn eat_p(&mut self, c: char) -> bool {
        let hit = self.is_p(c);
        self.pos += usize::from(hit);
        hit
    }
    fn expect_p(&mut self, c: char) -> Res<()> {
        if self.eat_p(c) { Ok(()) } else { Err(format!("expected '{c}', found {:?}", self.peek())) }
    }
    fn is_word(&self, w: &str) -> bool {
        matches!(self.peek(), Some(Tok::Word(x)) if x == w)
    }
    fn eat_word(&mut self, w: &str) -> bool {
        let hit = self.is_word(w);
        self.pos += usize::from(hit);
        hit
    }
    fn word(&mut self) -> Res<&'a str> {
        match self.next()? {
            Tok::Word(w) => Ok(w),
            t => Err(format!("expected a word, found {t:?}")),
        }
    }
    fn number(&mut self) -> Res<u64> {
        match self.next()? {
            Tok::Num(n) => n.parse().map_err(|_| format!("bad number {n}")),
            t => Err(format!("expected a number, found {t:?}")),
        }
    }
    fn num_text(&mut self) -> Res<String> {
        match self.next()? {
            Tok::Num(n) => Ok(n.clone()),
            t => Err(format!("expected a number, found {t:?}")),
        }
    }
    /// Skips a parenthesised group if one starts here. Other brackets are left
    /// alone, since after a modifier word they begin a type.
    fn skip_group(&mut self) {
        if !self.is_p('(') {
            return;
        }
        let mut depth = 0;
        while let Some(t) = self.peek() {
            match t {
                Tok::P('(' | '[' | '{') => depth += 1,
                Tok::P(')' | ']' | '}') => depth -= 1,
                _ => {}
            }
            if depth == 0 && !matches!(t, Tok::P(')' | ']' | '}')) {
                return;
            }
            self.pos += 1;
            if depth == 0 {
                return;
            }
        }
    }
    fn reg(&mut self, name: &str) -> Reg {
        if let Some(&r) = self.regs.get(name) {
            return r;
        }
        let r = self.reg_names.len();
        self.reg_names.push(name.to_string());
        self.regs.insert(name.to_string(), r);
        r
    }

    fn at_type(&self) -> bool {
        match self.peek() {
            Some(Tok::Word(w)) => {
                int_width(w).is_some()
                    || float_bits(w).is_some()
                    || matches!(w.as_str(), "void" | "ptr" | "label" | "metadata" | "token" | "target" | "opaque" | "x86_amx" | "bfloat" | "fp128" | "ppc_fp128")
            }
            Some(Tok::P('{' | '<' | '[')) | Some(Tok::Local(_)) => true,
            _ => false,
        }
    }

    fn ty(&mut self) -> Res<Type> {
        Ok(match self.next()? {
            Tok::Word(w) => match w.as_str() {
                "void" => Type::Void,
                "ptr" => {
                    if self.eat_word("addrspace") {
                        self.skip_group();
                        Type::Other("ptr addrspace".into())
                    } else {
                        Type::Ptr
                    }
                }
                "target" => {
                    self.skip_group();
                    Type::Other("target type".into())
                }
                w => {
                    if let Some(n) = int_width(w) {
                        Type::Int(n)
                    } else if let Some(n) = float_bits(w) {
                        Type::Float(n)
                    } else {
                        Type::Other(w.into())
                    }
                }
            },
            Tok::Local(n) => Type::Named(n.clone()),
            Tok::P('{') => self.struct_body(false)?,
            Tok::P('[') => {
                let n = self.number()?;
                self.eat_word("x");
                let t = self.ty()?;
                self.expect_p(']')?;
                Type::Array(Box::new(t), n)
            }
            Tok::P('<') => {
                if self.eat_p('{') {
                    let t = self.struct_body(true)?;
                    self.expect_p('>')?;
                    t
                } else {
                    if self.eat_word("vscale") {
                        return Err("scalable vector".into());
                    }
                    let n = self.number()?;
                    self.eat_word("x");
                    let t = self.ty()?;
                    self.expect_p('>')?;
                    Type::Vector(Box::new(t), n)
                }
            }
            t => return Err(format!("expected a type, found {t:?}")),
        })
    }

    fn struct_body(&mut self, packed: bool) -> Res<Type> {
        let mut fields = vec![];
        while !self.eat_p('}') {
            fields.push(self.ty()?);
            self.eat_p(',');
        }
        Ok(Type::Struct { fields, packed })
    }

    fn range_group(&mut self) -> Res<Range> {
        self.expect_p('(')?;
        self.ty()?;
        let lo = self.num_text()?;
        self.expect_p(',')?;
        let hi = self.num_text()?;
        self.expect_p(')')?;
        Ok(vec![(lo, hi)])
    }

    /// Reads one attribute (or any other modifier word) into `a`.
    fn attr(&mut self, a: &mut Attrs) -> Res<()> {
        let w = match self.next()? {
            Tok::Word(w) => w.as_str(),
            Tok::Str(_) => {
                if self.eat_p('=') {
                    self.next()?;
                }
                return Ok(());
            }
            Tok::AttrGroup(_) => return Ok(()),
            t => return Err(format!("expected an attribute, found {t:?}")),
        };
        match w {
            "noundef" => a.noundef = true,
            "nonnull" => a.nonnull = true,
            "noalias" => a.noalias = true,
            "readonly" | "readnone" => a.readonly = true,
            "nocapture" => a.uncaptured = true,
            "captures" => {
                a.uncaptured = matches!(self.peek_at(1), Some(Tok::Word(w)) if w == "none") && self.peek_at(2) == Some(&Tok::P(')'));
                self.skip_group();
            }
            "signext" => a.signext = true,
            "zeroext" => a.zeroext = true,
            "noreturn" => a.noreturn = true,
            "allocalign" => a.allocalign = true,
            "align" => {
                let paren = self.eat_p('(');
                a.align = Some(self.number()?);
                if paren {
                    self.expect_p(')')?;
                }
            }
            "dereferenceable" => {
                self.expect_p('(')?;
                a.dereferenceable = Some(self.number()?);
                self.expect_p(')')?;
            }
            "range" => a.range = Some(self.range_group()?),
            "byval" | "sret" | "inalloca" | "preallocated" | "byref" | "swiftself" | "swifterror" | "nest" | "inreg" => {
                a.passing = Some(w.into());
                if w == "byval" && self.eat_p('(') {
                    a.byval = Some(self.ty()?);
                    self.expect_p(')')?;
                }
                self.skip_group();
            }
            "cc" => a.convention = Some(format!("cc {}", self.number()?)),
            _ if w.ends_with("cc") && w != "ccc" => a.convention = Some(w.into()),
            _ => self.skip_group(),
        }
        Ok(())
    }

    /// Reads modifiers and attributes until a type begins.
    fn attrs_until_type(&mut self) -> Res<Attrs> {
        let mut a = Attrs::default();
        while !self.at_type() {
            self.attr(&mut a)?;
        }
        Ok(a)
    }

    /// Reads attributes until something that is not one (a value or punctuation).
    fn arg_attrs(&mut self) -> Res<Attrs> {
        let mut a = Attrs::default();
        loop {
            match self.peek() {
                Some(Tok::Word(w)) if !is_value_word(w) => self.attr(&mut a)?,
                Some(Tok::Str(_)) => self.attr(&mut a)?,
                _ => return Ok(a),
            }
        }
    }

    fn typed(&mut self) -> Res<Typed> {
        let t = self.ty()?;
        let v = self.value()?;
        Ok((t, v))
    }

    fn value(&mut self) -> Res<Value> {
        Ok(match self.next()? {
            Tok::Local(n) => Value::Reg(self.reg(n)),
            Tok::Global(n) => Value::Global(n.clone()),
            Tok::Num(n) => Value::Int(n.clone()),
            Tok::CStr(b) => Value::Bytes(b.clone()),
            Tok::P('+') => match self.word()? {
                "inf" => Value::Double(f64::INFINITY.to_bits()),
                "qnan" => Value::Double(f64::NAN.to_bits()),
                w => {
                    self.skip_group();
                    Value::Unsupported(format!("constant +{w}"))
                }
            },
            Tok::P('{') => Value::Agg(self.typed_list('}')?),
            Tok::P('[') => Value::Agg(self.typed_list(']')?),
            Tok::P('<') => {
                if self.eat_p('{') {
                    let v = self.typed_list('}')?;
                    self.expect_p('>')?;
                    Value::Agg(v)
                } else {
                    Value::Agg(self.typed_list('>')?)
                }
            }
            Tok::Word(w) => match w.as_str() {
                "true" => Value::Bool(true),
                "false" => Value::Bool(false),
                "null" => Value::Null,
                "undef" => Value::Undef,
                "poison" => Value::Poison,
                "zeroinitializer" => Value::Zero,
                "splat" => {
                    self.expect_p('(')?;
                    let v = self.typed()?;
                    self.expect_p(')')?;
                    Value::Splat(Box::new(v))
                }
                w if self.is_p('(') || w == "getelementptr" || is_const_flag_op(w) => {
                    {
                        let op = self.const_expr(w)?;
                        Value::Expr(Box::new(op))
                    }
                }
                "-inf" => Value::Double(f64::NEG_INFINITY.to_bits()),
                "-qnan" => Value::Double((-f64::NAN).to_bits()),
                w => match float_value(w) {
                    Some(v) => v,
                    None => Value::Unsupported(format!("constant {w}")),
                },
            },
            t => return Err(format!("expected a value, found {t:?}")),
        })
    }

    fn typed_list(&mut self, close: char) -> Res<Vec<Typed>> {
        let mut out = vec![];
        while !self.eat_p(close) {
            out.push(self.typed()?);
            self.eat_p(',');
        }
        Ok(out)
    }

    fn flags(&mut self) -> Flags {
        let mut f = Flags::default();
        while let Some(Tok::Word(w)) = self.peek() {
            match w.as_str() {
                "nsw" => f.nsw = true,
                "nuw" => f.nuw = true,
                "exact" => f.exact = true,
                "disjoint" => f.disjoint = true,
                "nneg" => f.nneg = true,
                "samesign" => f.samesign = true,
                "inbounds" => f.inbounds = true,
                "nusw" => f.nusw = true,
                "inrange" => {
                    self.pos += 1;
                    self.skip_group();
                    continue;
                }
                _ => break,
            }
            self.pos += 1;
        }
        f
    }

    fn fast(&mut self) -> Fast {
        let mut f = Fast::default();
        while let Some(Tok::Word(w)) = self.peek() {
            match w.as_str() {
                "nnan" => f.nnan = true,
                "ninf" => f.ninf = true,
                "nsz" => f.nsz = true,
                "contract" => f.contract = true,
                "arcp" | "afn" | "reassoc" => f.loose = true,
                "fast" => f = Fast { nnan: true, ninf: true, nsz: true, contract: true, loose: true },
                _ => break,
            }
            self.pos += 1;
        }
        f
    }

    fn const_expr(&mut self, w: &str) -> Res<Op> {
        let flags = self.flags();
        self.expect_p('(')?;
        let op = if let Some(b) = bin_op(w) {
            let (t, a) = self.typed()?;
            self.expect_p(',')?;
            let (_, b2) = self.typed()?;
            Op::Bin(b, flags, t, a, b2)
        } else if let Some(c) = cast_op(w) {
            let (t, v) = self.typed()?;
            if !self.eat_word("to") {
                return Err("expected 'to'".into());
            }
            Op::Cast(c, flags, t, v, self.ty()?)
        } else if w == "getelementptr" {
            self.gep(flags)?
        } else {
            return Err(format!("constant expression {w}"));
        };
        self.expect_p(')')?;
        Ok(op)
    }

    fn gep(&mut self, flags: Flags) -> Res<Op> {
        let ty = self.ty()?;
        self.expect_p(',')?;
        let base = self.typed()?;
        let mut idx = vec![];
        while self.is_p(',') && !matches!(self.peek_at(1), Some(Tok::Meta(_))) {
            self.pos += 1;
            self.flags();
            idx.push(self.typed()?);
        }
        Ok(Op::Gep(flags, ty, Box::new(base), idx))
    }

    fn label(&mut self) -> Res<String> {
        if !self.eat_word("label") {
            return Err("expected a label".into());
        }
        match self.next()? {
            Tok::Local(n) => Ok(n.clone()),
            t => Err(format!("expected a label, found {t:?}")),
        }
    }

    fn call(&mut self) -> Res<Op> {
        let fast = self.fast();
        let ret_attrs = self.attrs_until_type()?;
        let ret = self.ty()?;
        if self.is_p('(') {
            self.skip_group();
        }
        if self.is_word("asm") {
            return Ok(Op::Unsupported("inline assembly".into()));
        }
        let callee = self.value()?;
        self.expect_p('(')?;
        let mut args = vec![];
        while !self.eat_p(')') {
            let t = self.ty()?;
            if t == Type::Other("metadata".into()) {
                while !matches!(self.peek(), None | Some(Tok::P(',' | ')'))) {
                    self.pos += 1;
                    self.skip_group();
                }
                args.push((t, Attrs::default(), Value::Unsupported("metadata".into())));
            } else {
                let a = self.arg_attrs()?;
                args.push((t, a, self.value()?));
            }
            self.eat_p(',');
        }
        Ok(Op::Call(Box::new(Call { ret, ret_attrs, callee, args, noreturn: false, nounwind: false, fast })))
    }

    /// Reads trailing `, align N` and `, !kind !N` annotations of a load or store.
    fn memory_tail(&mut self) -> (Option<u64>, bool, bool, Option<Range>) {
        let (mut align, mut noundef, mut nonnull, mut range) = (None, false, false, None);
        while self.pos < self.toks.len() {
            if self.eat_word("align") {
                align = self.number().ok();
            } else if let Some(Tok::Meta(kind)) = self.peek() {
                self.pos += 1;
                match kind.as_str() {
                    "noundef" => noundef = true,
                    "nonnull" => nonnull = true,
                    "range" => {
                        if let Some(Tok::Meta(n)) = self.peek() {
                            range = self.meta_ranges.get(n).cloned();
                        }
                    }
                    _ => {}
                }
            } else {
                self.pos += 1;
            }
        }
        (align, noundef, nonnull, range)
    }

    fn how(&mut self) -> How {
        let atomic = self.eat_word("atomic");
        let volatile = self.eat_word("volatile");
        How { volatile, order: atomic.then(|| self.order()) }
    }

    /// The memory orderings named in the rest of the statement.
    fn order(&self) -> String {
        let known = ["unordered", "monotonic", "acquire", "release", "acq_rel", "seq_cst"];
        let words = self.toks[self.pos.min(self.toks.len())..].iter().filter_map(|t| if let Tok::Word(w) = &t.tok { Some(w.as_str()) } else { None });
        let mut out = words.filter(|w| known.contains(w)).collect::<Vec<_>>().join(" ");
        // Only among some threads: `singlethread` merely restrains the compiler.
        let scope = self.toks.windows(3).find(|t| t[0].tok == Tok::Word("syncscope".into()));
        if let Some([_, _, Token { tok: Tok::Str(s), .. }]) = scope {
            out += &format!(" within {}", String::from_utf8_lossy(s));
        }
        out
    }

    fn op(&mut self) -> Res<Op> {
        let w = self.word()?;
        if let Some(b) = bin_op(w) {
            let f = self.flags();
            let (t, a) = self.typed()?;
            self.expect_p(',')?;
            return Ok(Op::Bin(b, f, t, a, self.value()?));
        }
        let float_op = match w {
            "fadd" => Some(FBin::Add),
            "fsub" => Some(FBin::Sub),
            "fmul" => Some(FBin::Mul),
            "fdiv" => Some(FBin::Div),
            "frem" => Some(FBin::Rem),
            _ => None,
        };
        if let Some(b) = float_op {
            let f = self.fast();
            let (t, a) = self.typed()?;
            self.expect_p(',')?;
            return Ok(Op::FBin(b, f, t, a, self.value()?));
        }
        if let Some(c) = cast_op(w) {
            let fast = self.fast();
            if fast != Fast::default() {
                return Err("fast-math conversion".into());
            }
            let f = self.flags();
            let (t, v) = self.typed()?;
            if !self.eat_word("to") {
                return Err("expected 'to'".into());
            }
            return Ok(Op::Cast(c, f, t, v, self.ty()?));
        }
        Ok(match w {
            "icmp" => {
                let f = self.flags();
                let p = match self.word()? {
                    "eq" => Pred::Eq,
                    "ne" => Pred::Ne,
                    "ugt" => Pred::Ugt,
                    "uge" => Pred::Uge,
                    "ult" => Pred::Ult,
                    "ule" => Pred::Ule,
                    "sgt" => Pred::Sgt,
                    "sge" => Pred::Sge,
                    "slt" => Pred::Slt,
                    "sle" => Pred::Sle,
                    p => return Err(format!("comparison {p}")),
                };
                let (t, a) = self.typed()?;
                self.expect_p(',')?;
                Op::Icmp(p, f, t, a, self.value()?)
            }
            "fneg" => {
                let f = self.fast();
                let (t, v) = self.typed()?;
                Op::FNeg(f, t, v)
            }
            "fcmp" => {
                let f = self.fast();
                let p = self.word()?;
                let p = float_pred(p).ok_or_else(|| format!("comparison {p}"))?;
                let (t, a) = self.typed()?;
                self.expect_p(',')?;
                Op::Fcmp(p, f, t, a, self.value()?)
            }
            "fence" => Op::Fence(self.order()),
            "atomicrmw" => {
                if self.is_word("volatile") {
                    return Err("volatile access".into());
                }
                let op = match self.word()? {
                    "xchg" => Rmw::Xchg,
                    "add" => Rmw::Add,
                    "sub" => Rmw::Sub,
                    "and" => Rmw::And,
                    "nand" => Rmw::Nand,
                    "or" => Rmw::Or,
                    "xor" => Rmw::Xor,
                    "max" => Rmw::Max,
                    "min" => Rmw::Min,
                    "umax" => Rmw::UMax,
                    "umin" => Rmw::UMin,
                    w => return Err(format!("atomicrmw {w}")),
                };
                let (_, ptr) = self.typed()?;
                self.expect_p(',')?;
                let (ty, value) = self.typed()?;
                Op::AtomicRmw { op, ptr, ty, value, order: self.order() }
            }
            "cmpxchg" => {
                let weak = self.eat_word("weak");
                if self.is_word("volatile") {
                    return Err("volatile access".into());
                }
                let (_, ptr) = self.typed()?;
                self.expect_p(',')?;
                let (ty, expected) = self.typed()?;
                self.expect_p(',')?;
                let new = self.typed()?.1;
                Op::CmpXchg { ptr, ty, expected, new, weak, order: self.order() }
            }
            "select" => {
                if self.fast() != Fast::default() {
                    return Err("fast-math selection".into());
                }
                let c = self.typed()?;
                self.expect_p(',')?;
                let a = self.typed()?;
                self.expect_p(',')?;
                Op::Select(c, a, self.typed()?)
            }
            "freeze" => Op::Freeze(self.typed()?),
            "phi" => {
                if self.fast() != Fast::default() {
                    return Err("fast-math selection".into());
                }
                let t = self.ty()?;
                let mut inc = vec![];
                loop {
                    self.expect_p('[')?;
                    let v = self.value()?;
                    self.expect_p(',')?;
                    let Tok::Local(b) = self.next()? else { return Err("phi block".into()) };
                    self.expect_p(']')?;
                    inc.push((v, b.clone()));
                    if !(self.eat_p(',') && self.is_p('[')) {
                        break;
                    }
                }
                Op::Phi(t, inc)
            }
            "getelementptr" => {
                let f = self.flags();
                self.gep(f)?
            }
            "load" => {
                let access = self.how();
                let ty = self.ty()?;
                self.expect_p(',')?;
                let (_, ptr) = self.typed()?;
                let (align, noundef, nonnull, range) = self.memory_tail();
                Op::Load { access, ty, ptr, align, noundef, nonnull, range }
            }
            "store" => {
                let access = self.how();
                let (ty, value) = self.typed()?;
                self.expect_p(',')?;
                let (_, ptr) = self.typed()?;
                Op::Store { access, ty, value, ptr, align: self.memory_tail().0 }
            }
            "alloca" => {
                let ty = self.ty()?;
                let count = (self.is_p(',')
                    && matches!(self.peek_at(1), Some(Tok::Word(w)) if int_width(w).is_some()))
                .then(|| {
                    self.pos += 1;
                    self.typed()
                })
                .transpose()?;
                Op::Alloca { ty, count, align: self.memory_tail().0 }
            }
            "tail" | "musttail" | "notail" => {
                if !self.eat_word("call") {
                    return Err("expected 'call'".into());
                }
                self.call()?
            }
            "call" => self.call()?,
            "invoke" => {
                let op = self.call()?;
                let Op::Call(call) = op else { return Ok(op) };
                while !self.is_word("to") {
                    self.next()?;
                }
                self.pos += 1;
                let normal = self.label()?;
                if !self.eat_word("unwind") {
                    return Err("expected 'unwind'".into());
                }
                Op::Invoke(call, normal, self.label()?)
            }
            "landingpad" => {
                let ty = self.ty()?;
                let rest = &self.toks[self.pos..];
                let word = |t: Option<&Token>, w: &str| t.is_some_and(|t| t.tok == Tok::Word(w.into()));
                let all = (0..rest.len()).any(|i| word(rest.get(i), "cleanup") || word(rest.get(i), "catch") && word(rest.get(i + 2), "null"));
                let text = rest.iter().take_while(|t| !matches!(t.tok, Tok::Meta(_))).map(|t| format!("{:?} ", t.tok)).collect();
                Op::LandingPad(ty, Clauses { text, all })
            }
            "resume" => Op::Resume,
            "extractelement" => {
                let v = self.typed()?;
                self.expect_p(',')?;
                Op::ExtractElement(v, self.typed()?)
            }
            "insertelement" | "shufflevector" => {
                let a = self.typed()?;
                self.expect_p(',')?;
                let b = self.typed()?;
                self.expect_p(',')?;
                let c = self.typed()?;
                if w == "insertelement" { Op::InsertElement(a, b, c) } else { Op::Shuffle(a, b, c) }
            }
            "extractvalue" => {
                let v = self.typed()?;
                Op::ExtractValue(v, self.indices()?)
            }
            "insertvalue" => {
                let v = self.typed()?;
                self.expect_p(',')?;
                let x = self.typed()?;
                Op::InsertValue(v, x, self.indices()?)
            }
            "br" => {
                if self.is_word("label") {
                    Op::Br(self.label()?)
                } else {
                    let (_, c) = self.typed()?;
                    self.expect_p(',')?;
                    let t = self.label()?;
                    self.expect_p(',')?;
                    Op::CondBr(c, t, self.label()?)
                }
            }
            "switch" => {
                let v = self.typed()?;
                self.expect_p(',')?;
                let d = self.label()?;
                self.expect_p('[')?;
                let mut cases = vec![];
                while !self.eat_p(']') {
                    let (_, k) = self.typed()?;
                    self.expect_p(',')?;
                    cases.push((k, self.label()?));
                }
                Op::Switch(v, d, cases)
            }
            "ret" => {
                if self.eat_word("void") { Op::Ret(None) } else { Op::Ret(Some(self.typed()?)) }
            }
            "unreachable" => Op::Unreachable,
            w if w.starts_with("#dbg") => Op::Nop,
            w => Op::Unsupported(format!("instruction '{w}'")),
        })
    }

    fn indices(&mut self) -> Res<Vec<u64>> {
        let mut out = vec![];
        while self.is_p(',') && matches!(self.peek_at(1), Some(Tok::Num(_))) {
            self.pos += 1;
            out.push(self.number()?);
        }
        Ok(out)
    }

    /// Attributes from here to the end of the statement, including those in
    /// referenced groups.
    fn fn_attrs(&self, groups: &HashMap<String, FnAttrs>) -> FnAttrs {
        let mut a = attrs_in(&self.toks[self.pos.min(self.toks.len())..]);
        for t in &self.toks[self.pos.min(self.toks.len())..] {
            if let Tok::AttrGroup(g) = &t.tok
                && let Some(g) = groups.get(g) {
                    a.merge(g);
                }
        }
        a
    }

    fn header(&mut self, groups: &HashMap<String, FnAttrs>) -> Res<Function> {
        let before_name = || self.toks.iter().take_while(|t| !matches!(t.tok, Tok::Global(_)));
        let internal = before_name().any(|t| matches!(&t.tok, Tok::Word(w) if w == "internal" || w == "private"));
        let no_address = self.toks.iter().any(|t| t.tok == Tok::Word("unnamed_addr".into()));
        let weak = before_name().any(|t| t.tok == Tok::Word("extern_weak".into()));
        let ret_attrs = self.attrs_until_type()?;
        let ret = self.ty()?;
        let Tok::Global(name) = self.next()? else { return Err("expected a function name".into()) };
        self.expect_p('(')?;
        let mut params = vec![];
        let mut vararg = false;
        let mut unnamed = 0;
        while !self.eat_p(')') {
            if self.peek() == Some(&Tok::Dots) {
                self.pos += 1;
                vararg = true;
                continue;
            }
            let ty = self.ty()?;
            let attrs = self.arg_attrs()?;
            let reg = if let Some(Tok::Local(n)) = self.peek() {
                self.pos += 1;
                self.reg(n)
            } else {
                self.reg(&unnamed.to_string())
            };
            if self.reg_names[reg] == unnamed.to_string() {
                unnamed += 1;
            }
            params.push(Param { ty, attrs, reg });
            self.eat_p(',');
        }
        let attrs = self.fn_attrs(groups);
        Ok(Function {
            name: name.clone(),
            ret,
            ret_attrs,
            params,
            vararg,
            attrs,
            // An unlabelled entry block takes the next number after the parameters.
            blocks: vec![Block { name: unnamed.to_string(), insts: vec![] }],
            reg_names: vec![],
            internal,
            weak,
            unnamed: no_address,
        })
    }
}

fn is_value_word(w: &str) -> bool {
    matches!(w, "true" | "false" | "null" | "undef" | "poison" | "zeroinitializer" | "none" | "getelementptr" | "splat" | "blockaddress" | "dso_local_equivalent" | "no_cfi")
        || is_const_flag_op(w)
        || float_literal(w)
}

fn float_literal(w: &str) -> bool {
    let w = w.strip_prefix('-').unwrap_or(w);
    w.as_bytes().first().is_some_and(|c| c.is_ascii_digit()) || w.starts_with("f0x") || matches!(w, "inf" | "qnan" | "nan" | "snan")
}

fn is_const_flag_op(w: &str) -> bool {
    bin_op(w).is_some() || cast_op(w).is_some()
}

fn bin_op(w: &str) -> Option<BinOp> {
    Some(match w {
        "add" => BinOp::Add,
        "sub" => BinOp::Sub,
        "mul" => BinOp::Mul,
        "udiv" => BinOp::UDiv,
        "sdiv" => BinOp::SDiv,
        "urem" => BinOp::URem,
        "srem" => BinOp::SRem,
        "shl" => BinOp::Shl,
        "lshr" => BinOp::LShr,
        "ashr" => BinOp::AShr,
        "and" => BinOp::And,
        "or" => BinOp::Or,
        "xor" => BinOp::Xor,
        _ => return None,
    })
}

fn cast_op(w: &str) -> Option<Cast> {
    Some(match w {
        "trunc" => Cast::Trunc,
        "zext" => Cast::ZExt,
        "sext" => Cast::SExt,
        "ptrtoint" | "ptrtoaddr" => Cast::PtrToInt,
        "inttoptr" => Cast::IntToPtr,
        "bitcast" => Cast::BitCast,
        "fptrunc" => Cast::FpTrunc,
        "fpext" => Cast::FpExt,
        "fptosi" => Cast::FpToSi,
        "fptoui" => Cast::FpToUi,
        "sitofp" => Cast::SiToFp,
        "uitofp" => Cast::UiToFp,
        _ => return None,
    })
}

fn attrs_in(toks: &[Token]) -> FnAttrs {
    let mut a = FnAttrs::default();
    for (i, t) in toks.iter().enumerate() {
        let Tok::Word(w) = &t.tok else { continue };
        let at = |n: usize| toks.get(i + n).map(|t| &t.tok);
        match w.as_str() {
            "noreturn" => a.noreturn = true,
            "nounwind" => a.nounwind = true,
            "memory" => {
                let only = |w: &str| at(2) == Some(&Tok::Word(w.into())) && at(3) == Some(&Tok::P(')'));
                a.pure = only("none");
                a.readonly = a.pure || only("read");
            }
            "allockind" => {
                if let Some(Tok::Str(s)) = at(2) {
                    a.allockind = Some(String::from_utf8_lossy(s).into_owned());
                }
            }
            "allocsize" => {
                let num = |n: usize| match at(n) {
                    Some(Tok::Num(x)) => x.parse().ok(),
                    _ => None,
                };
                a.allocsize = num(2).map(|x| (x, if at(3) == Some(&Tok::P(',')) { num(4) } else { None }));
            }
            _ => {}
        }
    }
    a
}

fn float_value(w: &str) -> Option<Value> {
    let hex = |h: &str| u64::from_str_radix(h, 16).ok();
    if let Some(h) = w.strip_prefix("f0x") {
        return hex(h).map(|b| Value::FloatBits(b.into()));
    }
    if let Some(h) = w.strip_prefix("0xH") {
        return hex(h).map(|b| Value::FloatBits(b.into()));
    }
    if let Some(h) = w.strip_prefix("0xK") {
        return u128::from_str_radix(h, 16).ok().map(Value::FloatBits);
    }
    if let Some(h) = w.strip_prefix("0x") {
        return hex(h).map(Value::Double);
    }
    float_literal(w).then(|| w.parse::<f64>().ok()).flatten().map(|x| Value::Double(x.to_bits()))
}

fn float_pred(w: &str) -> Option<FPred> {
    let p = |less, equal, greater, unordered| Some(FPred { less, equal, greater, unordered });
    match w {
        "false" => p(false, false, false, false),
        "true" => p(true, true, true, true),
        "ord" => p(true, true, true, false),
        "uno" => p(false, false, false, true),
        _ => {
            let u = match w.as_bytes().first()? {
                b'o' => false,
                b'u' => true,
                _ => return None,
            };
            match &w[1..] {
                "eq" => p(false, true, false, u),
                "ne" => p(true, false, true, u),
                "gt" => p(false, false, true, u),
                "ge" => p(false, true, true, u),
                "lt" => p(true, false, false, u),
                "le" => p(true, true, false, u),
                _ => None,
            }
        }
    }
}

fn meta_range(st: &[Token]) -> Option<(String, Range)> {
    let empty = HashMap::new();
    let mut c = Cursor::new(st, &empty);
    let Tok::Meta(name) = c.next().ok()? else { return None };
    c.expect_p('=').ok()?;
    c.expect_p('!').ok()?;
    c.expect_p('{').ok()?;
    let mut nums = vec![];
    while !c.eat_p('}') {
        c.ty().ok()?;
        nums.push(c.num_text().ok()?);
        c.eat_p(',');
    }
    if nums.is_empty() || nums.len() % 2 != 0 {
        return None;
    }
    Some((name.clone(), nums.chunks(2).map(|p| (p[0].clone(), p[1].clone())).collect()))
}

pub fn parse_module(text: &str) -> Res<Module> {
    let toks = lex(text)?;
    let stmts = statements(&toks);
    let mut m = Module::default();
    let elsewhere = match text.split_once("target triple = \"") {
        Some((_, triple)) => !triple.starts_with("x86_64"),
        None => cfg!(not(target_arch = "x86_64")),
    };
    m.may_fuse = elsewhere || text.contains("+fma");

    // Attribute groups and range metadata are defined after their uses.
    let mut groups = HashMap::new();
    let mut ranges = HashMap::new();
    for st in &stmts {
        match &st[0].tok {
            Tok::Word(w) if w == "attributes" => {
                if let Some(Tok::AttrGroup(g)) = st.get(1).map(|t| &t.tok) {
                    groups.insert(g.clone(), attrs_in(st));
                }
            }
            Tok::Meta(_) => {
                if let Some((n, r)) = meta_range(st) {
                    ranges.insert(n, r);
                }
            }
            _ => {}
        }
    }

    let mut i = 0;
    while i < stmts.len() {
        let st = stmts[i];
        i += 1;
        let fail = |e: String| format!("line {}: {e}", st[0].line);
        let mut c = Cursor::new(st, &ranges);
        match &st[0].tok {
            Tok::Word(w) if w == "declare" => {
                c.pos = 1;
                // An unreadable declaration only matters if something calls it.
                if let Ok(mut f) = c.header(&groups) {
                    f.blocks.clear();
                    m.functions.insert(f.name.clone(), f);
                }
            }
            Tok::Word(w) if w == "define" => {
                c.pos = 1;
                let header = c.header(&groups);
                let end = stmts[i..].iter().position(|s| s[0].tok == Tok::P('}'));
                let body = &stmts[i..i + end.ok_or_else(|| fail("function body has no end".into()))?];
                i += body.len() + 1;
                match header {
                    Ok(f) => {
                        let f = function_body(f, body, c, &groups);
                        m.functions.insert(f.name.clone(), f);
                    }
                    Err(e) => {
                        // Keep the name, so asking for it explains what is wrong.
                        if let Some(name) = st.iter().find_map(|t| match &t.tok {
                            Tok::Global(n) => Some(n.clone()),
                            _ => None,
                        }) {
                            m.functions.insert(name.clone(), unreadable(name, e));
                        }
                    }
                }
            }
            Tok::Local(name) if st.get(2).is_some_and(|t| t.tok == Tok::Word("type".into())) => {
                c.pos = 3;
                m.types.insert(name.clone(), c.ty().map_err(fail)?);
            }
            Tok::Global(name) if st.get(1).is_some_and(|t| t.tok == Tok::P('=')) => {
                c.pos = 2;
                global(&mut m, name, &mut c);
            }
            _ => {}
        }
    }
    Ok(m)
}

fn unreadable(name: String, why: String) -> Function {
    Function {
        name,
        ret: Type::Void,
        ret_attrs: Attrs::default(),
        params: vec![],
        vararg: false,
        attrs: FnAttrs::default(),
        blocks: vec![Block {
            name: "0".into(),
            insts: vec![Inst { dst: None, op: Op::Unsupported(format!("function signature ({why})")) }],
        }],
        reg_names: vec![],
        internal: false,
        weak: false,
        unnamed: false,
    }
}

fn global(m: &mut Module, name: &str, c: &mut Cursor) {
    let (mut external, mut internal, mut thread_local, mut weak, mut unnamed) = (false, false, false, false, false);
    while let Some(t) = c.peek() {
        c.pos += 1;
        let Tok::Word(w) = t else { continue };
        match w.as_str() {
            "external" => external = true,
            "unnamed_addr" => unnamed = true,
            "extern_weak" => (external, weak) = (true, true),
            "internal" | "private" => internal = true,
            "thread_local" => {
                thread_local = true;
                c.skip_group();
            }
            "alias" => {
                let target = c.toks[c.pos..].iter().find_map(|t| match &t.tok {
                    Tok::Global(n) => Some(n.clone()),
                    _ => None,
                });
                if let Some(t) = target {
                    m.aliases.insert(name.into(), t);
                }
                return;
            }
            "constant" | "global" => {
                let Ok(ty) = c.ty() else { return };
                let init = if external {
                    None
                } else {
                    Some(c.value().unwrap_or_else(|e| Value::Unsupported(format!("initialiser ({e})"))))
                };
                let align = c.memory_tail().0;
                m.globals.insert(name.into(), Global { ty, init, constant: w == "constant", align, external, internal, thread_local, weak, unnamed });
                return;
            }
            _ => c.skip_group(),
        }
    }
}

fn function_body(mut f: Function, body: &[&[Token]], header: Cursor, groups: &HashMap<String, FnAttrs>) -> Function {
    let mut regs = header.regs;
    let mut names = header.reg_names;
    for (n, st) in body.iter().enumerate() {
        let mut c = Cursor { toks: st, pos: 0, regs, reg_names: names, meta_ranges: header.meta_ranges };
        if let Tok::Label(l) = &st[0].tok {
            if n == 0 {
                f.blocks[0].name = l.clone();
            } else {
                f.blocks.push(Block { name: l.clone(), insts: vec![] });
            }
        } else {
            let mut dst = None;
            if let (Tok::Local(d), Some(Tok::P('='))) = (&st[0].tok, st.get(1).map(|t| &t.tok)) {
                dst = Some(c.reg(d));
                c.pos = 2;
            }
            let mut op = c.op().unwrap_or_else(Op::Unsupported);
            if let Op::Call(call) | Op::Invoke(call, ..) = &mut op {
                let a = c.fn_attrs(groups);
                (call.noreturn, call.nounwind) = (a.noreturn, a.nounwind);
            }
            f.blocks.last_mut().unwrap().insts.push(Inst { dst, op });
        }
        regs = c.regs;
        names = c.reg_names;
    }
    f.reg_names = names;
    f
}

#[cfg(test)]
mod tests {
    use super::*;

    fn func(text: &str) -> Function {
        parse_module(text).unwrap().functions.into_values().find(|f| !f.blocks.is_empty()).unwrap()
    }

    #[test]
    fn unlabelled_entry_block_is_numbered_after_params() {
        let f = func("define i32 @f(i32 noundef %0, i32 %1) {\n  br label %3\n3: ; preds = %2\n  %4 = phi i32 [ %0, %2 ]\n  ret i32 %4\n}\n");
        assert_eq!(f.blocks[0].name, "2");
        assert_eq!(f.blocks[1].name, "3");
        assert_eq!(f.blocks[1].insts[0].op, Op::Phi(Type::Int(32), vec![(Value::Reg(0), "2".into())]));
        assert!(f.params[0].attrs.noundef && !f.params[1].attrs.noundef);
    }

    #[test]
    fn flags_and_attributes() {
        let f = func("define noundef range(i32 0, -5) i32 @f(ptr noalias noundef nonnull align 4 dereferenceable(8) %p) unnamed_addr #0 {\nstart:\n  %x = add nuw nsw i32 1, -2\n  ret i32 %x\n}\n");
        let a = &f.params[0].attrs;
        assert_eq!((a.noalias, a.nonnull, a.align, a.dereferenceable), (true, true, Some(4), Some(8)));
        assert_eq!(f.ret_attrs.range, Some(vec![("0".into(), "-5".into())]));
        let Op::Bin(BinOp::Add, fl, _, _, b) = &f.blocks[0].insts[0].op else { panic!() };
        assert!(fl.nuw && fl.nsw);
        assert_eq!(*b, Value::Int("-2".into()));
    }

    #[test]
    fn struct_return_type_after_linkage() {
        let f = func("define internal { i32, i32 } @f(i32 %x) unnamed_addr #0 {\nstart:\n  ret { i32, i32 } poison\n}\n");
        assert_eq!(f.params.len(), 1);
        assert!(f.internal && matches!(f.ret, Type::Struct { .. }));
    }

    #[test]
    fn switch_spans_lines() {
        let f = func("define void @f(i8 %x) {\n  switch i8 %x, label %d [\n    i8 1, label %a\n    i8 -1, label %b\n  ], !prof !3\na:\n  ret void\nb:\n  ret void\nd:\n  unreachable\n}\n");
        assert_eq!(f.blocks[0].successors(), ["d", "a", "b"]);
        assert_eq!(f.blocks.len(), 4);
    }

    #[test]
    fn noreturn_through_attribute_group() {
        let m = parse_module("declare void @die() #1\ndefine void @f() {\n  tail call void @die(ptr align 8 @g) #2\n  unreachable\n}\nattributes #1 = { cold noreturn }\nattributes #2 = { newattr(x: y) noreturn }\n").unwrap();
        assert!(m.functions["die"].attrs.noreturn);
        let Op::Call(c) = &m.functions["f"].blocks[0].insts[0].op else { panic!() };
        assert!(c.noreturn);
    }

    #[test]
    fn load_metadata_and_constant_gep() {
        let f = func("define i8 @f() {\n  %x = load i8, ptr getelementptr inbounds nuw (i8, ptr @g, i64 3), align 1, !range !7, !noundef !8\n  ret i8 %x\n}\n!7 = !{i8 0, i8 2}\n!8 = !{}\n");
        let Op::Load { ptr, noundef, range, align, .. } = &f.blocks[0].insts[0].op else { panic!() };
        assert!(matches!(ptr, Value::Expr(e) if matches!(**e, Op::Gep(..))));
        assert_eq!((*noundef, *align), (true, Some(1)));
        assert_eq!(*range, Some(vec![("0".into(), "2".into())]));
    }

    #[test]
    fn unknown_syntax_stays_local() {
        let m = parse_module("@g = private constant <{ ptr, [2 x i8] }> <{ ptr @h, [2 x i8] c\"\\00a\" }>, align 8, !guid !1\ndefine i32 @bad() !guid !2 {\n  %x = quantumadd i32 1, 2\n  ret i32 %x\n}\ndefine i32 @good() {\n  ret i32 1\n}\n").unwrap();
        assert!(matches!(m.functions["bad"].blocks[0].insts[0].op, Op::Unsupported(_)));
        assert!(matches!(m.functions["good"].blocks[0].insts[0].op, Op::Ret(_)));
        assert!(matches!(&m.globals["g"].init, Some(Value::Agg(v)) if v[1].1 == Value::Bytes(vec![0, b'a'])));
    }

    #[test]
    fn floats_and_allocators() {
        let m = parse_module("declare noalias ptr @get(i64, i64 allocalign) #3\ndefine float @f(float %x) {\n  %a = fadd nnan float %x, 1.500000e+00\n  %b = fmul float %a, 0x3FB99999A0000000\n  %c = fcmp ule float %b, +inf\n  %d = select i1 %c, float %b, float -2.5e-01\n  ret float %d\n}\nattributes #3 = { allockind(\"alloc,uninitialized,aligned\") allocsize(0) memory(none) }\n").unwrap();
        let get = &m.functions["get"];
        assert_eq!(get.attrs.allockind.as_deref(), Some("alloc,uninitialized,aligned"));
        assert_eq!(get.attrs.allocsize, Some((0, None)));
        assert!(get.attrs.pure && get.params[1].attrs.allocalign);
        let ops: Vec<_> = m.functions["f"].blocks[0].insts.iter().map(|i| &i.op).collect();
        assert!(matches!(ops[0], Op::FBin(FBin::Add, Fast { nnan: true, .. }, _, _, Value::Double(b)) if f64::from_bits(*b) == 1.5));
        assert!(matches!(ops[2], Op::Fcmp(FPred { less: true, equal: true, greater: false, unordered: true }, ..)));
        assert!(matches!(ops[3], Op::Select(_, _, (_, Value::Double(b))) if f64::from_bits(*b) == -0.25));
    }

    #[test]
    fn struct_layout() {
        let m = parse_module("%S = type { i8, i32, i16 }\n").unwrap();
        let s = Type::Named("S".into());
        assert_eq!((m.field_offset(&s, 1), m.field_offset(&s, 2), m.size_of(&s)), (Ok(4), Ok(8), Ok(12)));
    }
}
