//! Checks whether functions compiled from different languages behave the same,
//! by comparing their LLVM IR.

mod affine;
pub mod cfg;
mod compare;
pub mod equiv;
pub mod exec;
mod float;
mod heap;
mod induct;
mod intrinsics;
pub mod ir;
pub mod languages;
mod lexer;
pub mod memory;
mod names;
pub mod parser;
pub mod replay;
pub mod suite;
pub mod sym;
mod world;
