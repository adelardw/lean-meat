//! The second word of a key: what the argument's type is compared with. It is a node of the file, whose lowest two bits
//! are 0 (`NU`), so they say how the node is meant. 0: the type (td) of the argument's head. LEVEL: the argument is a
//! sort, its type `Sort` of the level above the bits. LITERAL: a literal, its type is this node. CONTEXT: a variable of
//! the context, this node is its domain, read in the context below the variable.
use crate::heap::NU;

const _: () = assert!(NU == 4);
pub const LEVEL: u32 = 1;
pub const LITERAL: u32 = 2;
pub const CONTEXT: u32 = 3;
