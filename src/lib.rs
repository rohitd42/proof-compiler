//! Checks whether functions compiled from different languages behave the same,
//! by comparing their LLVM IR.

pub mod cfg;
pub mod equiv;
pub mod exec;
mod intrinsics;
pub mod ir;
pub mod languages;
mod lexer;
pub mod memory;
pub mod parser;
pub mod replay;
pub mod suite;
pub mod sym;
