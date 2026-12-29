//! The subset of LLVM IR the checker understands, independent of source language.

use std::collections::HashMap;

pub type Reg = usize;

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Type {
    Void,
    Int(u32),
    Ptr,
    Float(u32),
    Array(Box<Type>, u64),
    Vector(Box<Type>, u64),
    Struct { fields: Vec<Type>, packed: bool },
    Named(String),
    /// Types that only need to be recognised (label, metadata, target types).
    Other(String),
}

impl std::fmt::Display for Type {
    fn fmt(&self, f: &mut std::fmt::Formatter) -> std::fmt::Result {
        match self {
            Type::Void => write!(f, "void"),
            Type::Int(n) => write!(f, "i{n}"),
            Type::Ptr => write!(f, "ptr"),
            Type::Float(n) => write!(f, "f{n}"),
            Type::Array(t, n) => write!(f, "[{n} x {t}]"),
            Type::Vector(t, n) => write!(f, "<{n} x {t}>"),
            Type::Struct { fields, .. } => {
                let fields: Vec<_> = fields.iter().map(|t| t.to_string()).collect();
                write!(f, "{{ {} }}", fields.join(", "))
            }
            Type::Named(n) => write!(f, "%{n}"),
            Type::Other(n) => write!(f, "{n}"),
        }
    }
}

#[derive(Clone, Debug, PartialEq)]
pub enum Value {
    Reg(Reg),
    /// Decimal digits, with a leading `-` when negative.
    Int(String),
    Bool(bool),
    /// The bits of a `double`, converted to the constant's own type when used.
    Double(u64),
    /// Bits in the format of the constant's own type.
    FloatBits(u128),
    Null,
    Undef,
    Poison,
    Zero,
    Bytes(Vec<u8>),
    Agg(Vec<(Type, Value)>),
    /// A vector with the same value in every lane.
    Splat(Box<Typed>),
    Global(String),
    Expr(Box<Op>),
    Unsupported(String),
}

pub type Typed = (Type, Value);

/// Inclusive-exclusive value ranges as written in IR; bounds may wrap.
pub type Range = Vec<(String, String)>;

#[derive(Clone, Debug, Default, PartialEq)]
pub struct Attrs {
    pub noundef: bool,
    pub nonnull: bool,
    pub noalias: bool,
    /// Nothing is written through this pointer.
    pub readonly: bool,
    /// The callee keeps no copy of this pointer.
    pub uncaptured: bool,
    pub signext: bool,
    pub zeroext: bool,
    pub noreturn: bool,
    pub align: Option<u64>,
    pub dereferenceable: Option<u64>,
    pub range: Option<Range>,
    /// This argument is an allocation's alignment.
    pub allocalign: bool,
    /// `byval`, `sret` and similar attributes that change how an argument is passed.
    pub passing: Option<String>,
    /// The type copied for a `byval` argument.
    pub byval: Option<Type>,
    /// A calling convention other than the C one.
    pub convention: Option<String>,
}

#[derive(Clone, Copy, Debug, Default, PartialEq)]
pub struct Flags {
    pub nsw: bool,
    pub nuw: bool,
    pub exact: bool,
    pub disjoint: bool,
    pub nneg: bool,
    pub samesign: bool,
    pub inbounds: bool,
    pub nusw: bool,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BinOp { Add, Sub, Mul, UDiv, SDiv, URem, SRem, Shl, LShr, AShr, And, Or, Xor }

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Pred { Eq, Ne, Ugt, Uge, Ult, Ule, Sgt, Sge, Slt, Sle }

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Cast {
    Trunc, ZExt, SExt, PtrToInt, IntToPtr, BitCast,
    FpTrunc, FpExt, FpToSi, FpToUi, SiToFp, UiToFp,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum FBin { Add, Sub, Mul, Div, Rem }

/// Fast-math permissions that change results.
#[derive(Clone, Copy, Debug, Default, PartialEq)]
pub struct Fast {
    pub nnan: bool,
    pub ninf: bool,
    pub nsz: bool,
    /// A product and a sum may be rounded once, if the processor can.
    pub contract: bool,
    /// Reordering and approximation: results depend on later compiler choices.
    pub loose: bool,
}

/// Float comparison: true if any listed relation holds.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct FPred {
    pub less: bool,
    pub equal: bool,
    pub greater: bool,
    pub unordered: bool,
}

#[derive(Clone, Debug, PartialEq)]
pub struct Call {
    pub ret: Type,
    pub ret_attrs: Attrs,
    pub callee: Value,
    pub args: Vec<(Type, Attrs, Value)>,
    pub noreturn: bool,
    /// Never throws.
    pub nounwind: bool,
    pub fast: Fast,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Rmw { Xchg, Add, Sub, And, Nand, Or, Xor, Max, Min, UMax, UMin }

/// What makes a memory access more than a plain one.
#[derive(Clone, Debug, Default, PartialEq)]
pub struct How {
    pub volatile: bool,
    /// The memory ordering of an atomic access.
    pub order: Option<String>,
}

/// Which exceptions a landing pad takes.
#[derive(Clone, Debug, PartialEq)]
pub struct Clauses {
    pub text: String,
    /// Every exception, whatever its type.
    pub all: bool,
}

#[derive(Clone, Debug, PartialEq)]
pub enum Op {
    Bin(BinOp, Flags, Type, Value, Value),
    FNeg(Fast, Type, Value),
    FBin(FBin, Fast, Type, Value, Value),
    Fcmp(FPred, Fast, Type, Value, Value),
    AtomicRmw { op: Rmw, ptr: Value, ty: Type, value: Value, order: String },
    CmpXchg { ptr: Value, ty: Type, expected: Value, new: Value, weak: bool, order: String },
    Fence(String),
    Icmp(Pred, Flags, Type, Value, Value),
    Cast(Cast, Flags, Type, Value, Type),
    Select(Typed, Typed, Typed),
    Freeze(Typed),
    Phi(Type, Vec<(Value, String)>),
    Gep(Flags, Type, Box<Typed>, Vec<Typed>),
    Load { access: How, ty: Type, ptr: Value, align: Option<u64>, noundef: bool, nonnull: bool, range: Option<Range> },
    Store { access: How, ty: Type, value: Value, ptr: Value, align: Option<u64> },
    Alloca { ty: Type, count: Option<Typed>, align: Option<u64> },
    Call(Box<Call>),
    /// A call that continues at the first label, or at the second if it throws.
    Invoke(Box<Call>, String, String),
    /// Where a thrown exception lands, giving a description of it.
    LandingPad(Type, Clauses),
    Resume,
    ExtractElement(Typed, Typed),
    InsertElement(Typed, Typed, Typed),
    Shuffle(Typed, Typed, Typed),
    ExtractValue(Typed, Vec<u64>),
    InsertValue(Typed, Typed, Vec<u64>),
    Br(String),
    CondBr(Value, String, String),
    Switch(Typed, String, Vec<(Value, String)>),
    Ret(Option<Typed>),
    Unreachable,
    Nop,
    Unsupported(String),
}

impl Op {
    pub fn as_call(&self) -> Option<&Call> {
        match self {
            Op::Call(c) | Op::Invoke(c, ..) => Some(c),
            _ => None,
        }
    }
}

#[derive(Clone, Debug)]
pub struct Inst {
    pub dst: Option<Reg>,
    pub op: Op,
}

#[derive(Clone, Debug)]
pub struct Block {
    pub name: String,
    pub insts: Vec<Inst>,
}

impl Block {
    pub fn successors(&self) -> Vec<&str> {
        match self.insts.last().map(|i| &i.op) {
            Some(Op::Br(t)) => vec![t],
            Some(Op::CondBr(_, t, f) | Op::Invoke(_, t, f)) => vec![t, f],
            Some(Op::Switch(_, d, cases)) => {
                let mut out = vec![d.as_str()];
                out.extend(cases.iter().map(|(_, t)| t.as_str()));
                out
            }
            _ => vec![],
        }
    }
}

#[derive(Clone, Debug)]
pub struct Param {
    pub ty: Type,
    pub attrs: Attrs,
    pub reg: Reg,
}

/// Function attributes that matter to the checker.
#[derive(Clone, Debug, Default, PartialEq)]
pub struct FnAttrs {
    pub noreturn: bool,
    /// Does not read or write any memory.
    pub pure: bool,
    /// Does not write any memory the caller can see.
    pub readonly: bool,
    /// Never throws.
    pub nounwind: bool,
    /// LLVM's description of an allocation function, such as `alloc,zeroed,aligned`.
    pub allockind: Option<String>,
    /// Which argument holds the size, and optionally the element count.
    pub allocsize: Option<(usize, Option<usize>)>,
}

impl FnAttrs {
    pub fn merge(&mut self, o: &FnAttrs) {
        self.noreturn |= o.noreturn;
        self.pure |= o.pure;
        self.readonly |= o.readonly;
        self.nounwind |= o.nounwind;
        self.allockind = self.allockind.take().or_else(|| o.allockind.clone());
        self.allocsize = self.allocsize.or(o.allocsize);
    }
}

#[derive(Clone, Debug)]
pub struct Function {
    pub name: String,
    pub ret: Type,
    pub ret_attrs: Attrs,
    pub params: Vec<Param>,
    pub vararg: bool,
    pub attrs: FnAttrs,
    /// Empty for declarations.
    pub blocks: Vec<Block>,
    pub reg_names: Vec<String>,
    /// Private to its module, so not a candidate for comparison by default.
    pub internal: bool,
    /// May turn out not to exist, and then its address is null.
    pub weak: bool,
    /// Its address means nothing, so it may be merged with an equal one.
    pub unnamed: bool,
}

#[derive(Clone, Debug)]
pub struct Global {
    pub ty: Type,
    pub init: Option<Value>,
    pub constant: bool,
    pub align: Option<u64>,
    /// Defined elsewhere, so its name means the same thing to everyone.
    pub external: bool,
    pub internal: bool,
    pub thread_local: bool,
    /// See `Function::weak`.
    pub weak: bool,
    /// See `Function::unnamed`.
    pub unnamed: bool,
}

#[derive(Clone, Debug, Default)]
pub struct Module {
    pub types: HashMap<String, Type>,
    pub globals: HashMap<String, Global>,
    pub aliases: HashMap<String, String>,
    pub functions: HashMap<String, Function>,
    /// Functions that do nothing, as patterns for `names::matches`. Set by the
    /// language configuration.
    pub ignored_calls: Vec<String>,
    /// Functions that end the program abnormally, whatever else they do. Set likewise.
    pub aborting_calls: Vec<String>,
    /// The processor this is meant for may be able to multiply and add in one step,
    /// rounding once.
    pub may_fuse: bool,
}

fn round_up(n: u64, align: u64) -> u64 {
    n.div_ceil(align.max(1)) * align.max(1)
}

impl Module {
    pub fn function(&self, name: &str) -> Option<&Function> {
        let mut name = name;
        for _ in 0..8 {
            if let Some(f) = self.functions.get(name) {
                return Some(f);
            }
            name = self.aliases.get(name)?;
        }
        None
    }

    /// The name a global variable has on both sides. Each thread having its own is
    /// part of it: such a variable is not the same thing as a shared one.
    pub fn plain_name(&self, name: &str) -> String {
        let own = self.globals.get(name).is_some_and(|g| g.thread_local);
        crate::names::plain(name) + if own { " (thread-local)" } else { "" }
    }

    /// Look through a named struct type.
    pub fn resolve<'a>(&'a self, ty: &'a Type) -> &'a Type {
        let mut ty = ty;
        while let Type::Named(n) = ty {
            match self.types.get(n) {
                Some(t) => ty = t,
                None => break,
            }
        }
        ty
    }

    /// Replace every named type, so types from two modules can be compared.
    pub fn expand(&self, ty: &Type) -> Type {
        match self.resolve(ty) {
            Type::Array(t, n) => Type::Array(Box::new(self.expand(t)), *n),
            Type::Vector(t, n) => Type::Vector(Box::new(self.expand(t)), *n),
            Type::Struct { fields, packed } => Type::Struct {
                fields: fields.iter().map(|t| self.expand(t)).collect(),
                packed: *packed,
            },
            t => t.clone(),
        }
    }

    pub fn align_of(&self, ty: &Type) -> Result<u64, String> {
        Ok(match self.resolve(ty) {
            Type::Int(n) => u64::from(n.div_ceil(8)).next_power_of_two().min(16),
            Type::Ptr => 8,
            Type::Float(n) => u64::from(n.div_ceil(8)).next_power_of_two(),
            Type::Array(t, _) => self.align_of(t)?,
            Type::Vector(..) => self.store_size(ty)?.next_power_of_two(),
            Type::Struct { packed: true, .. } => 1,
            Type::Struct { fields, .. } => {
                let mut a = 1;
                for t in fields {
                    a = a.max(self.align_of(t)?);
                }
                a
            }
            t => return Err(format!("layout of type {t}")),
        })
    }

    /// Bytes a load or store of this type touches.
    pub fn store_size(&self, ty: &Type) -> Result<u64, String> {
        Ok(match self.resolve(ty) {
            Type::Int(n) => u64::from(n.div_ceil(8)),
            Type::Ptr => 8,
            Type::Float(n) => u64::from(n.div_ceil(8)),
            Type::Array(t, n) => self
                .size_of(t)?
                .checked_mul(*n)
                .ok_or_else(|| "array type too large".to_string())?,
            Type::Vector(t, n) => (self.bits(t)? * n).div_ceil(8),
            t @ Type::Struct { fields, .. } => self.field_offset(t, fields.len())?,
            t => return Err(format!("layout of type {t}")),
        })
    }

    /// Width of a number or pointer, as packed in a vector.
    pub fn bits(&self, ty: &Type) -> Result<u64, String> {
        match self.resolve(ty) {
            Type::Int(n) | Type::Float(n) => Ok(u64::from(*n)),
            Type::Ptr => Ok(64),
            t => Err(format!("vector of {t}")),
        }
    }

    /// Distance between consecutive array elements of this type.
    pub fn size_of(&self, ty: &Type) -> Result<u64, String> {
        Ok(round_up(self.store_size(ty)?, self.align_of(ty)?))
    }

    /// Byte offset of a struct field; `index == len` gives the struct's size.
    pub fn field_offset(&self, ty: &Type, index: usize) -> Result<u64, String> {
        let Type::Struct { fields, packed } = self.resolve(ty) else {
            return Err(format!("field of non-struct type {ty}"));
        };
        if index > fields.len() {
            return Err(format!("field {index} of {ty}"));
        }
        let mut at = 0;
        for (i, f) in fields.iter().enumerate() {
            if !packed {
                at = round_up(at, self.align_of(f)?);
            }
            if i == index {
                return Ok(at);
            }
            at += self.size_of(f)?;
        }
        Ok(round_up(at, self.align_of(ty)?))
    }
}
