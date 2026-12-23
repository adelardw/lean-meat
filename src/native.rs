//! Powers and shifts to the left: the two native operations whose result can be much longer than what they are given.
//! Three answers are told apart: computed, refused by Lean's kernel, and not computed because of a limit. Lean's
//! limits are measured on `leanchecker` 4.38.0-rc1, asked as a black box.
use crate::nat::Nat;

/// Lean's kernel refuses a power or a shift by so much or more, whatever the base of the power (0 shifted is 0 all the
/// same).
const COUNT: u64 = 1 << 32;
/// Lean's kernel refuses a number of more words (of 64 bits): 128 MB.
const WORDS: u64 = 1 << 24;
/// A power of 2 or more is computed up to this exponent: with a larger one Lean's kernel computes none, because it
/// takes at least 8 bytes for each factor, whatever the result needs.
const EXP: u64 = 1 << 24;
/// Bits of a number that no memory holds together with what is made on the way to it.
const HOLDS: u64 = 1 << 33;

pub enum Long {
    Is(Nat),
    /// Lean's kernel refuses the operation for good, and with it the declaration: the term stays as it is.
    Refused,
    /// Not computed because of a limit, though the number may not be too long for Lean's kernel in another version, or
    /// for a more patient program. The term stays as it is, and from now on no file is rejected: "different" may come
    /// from here (`Exprs::unknown`).
    Over,
}

pub fn shl(a: &Nat, b: &Nat) -> Long {
    if a.is_zero() {
        return Long::Is(Nat::from_u64(0));
    }
    let Some(s) = b.to_u64().filter(|&s| s < COUNT) else { return Long::Refused };
    // Lean's kernel makes room for one word more than the shorter results need
    if s <= EXP || a.bits().div_ceil(64) + s / 64 + 1 <= WORDS {
        Long::Is(a.shl(s))
    } else if a.bits() + s > WORDS * 64 {
        Long::Refused
    } else {
        Long::Over
    }
}
pub fn pow(a: &Nat, b: &Nat) -> Long {
    let Some(e) = b.to_u64().filter(|&e| e < COUNT) else { return Long::Refused };
    let n = a.bits();
    if n <= 1 {
        return Long::Is(Nat::from_u64((n == 1 || e == 0) as u64));
    }
    // a >= 2^(n - 1), so the result has more bits than this
    let least = (n - 1).saturating_mul(e);
    if e <= EXP && least <= HOLDS {
        Long::Is(a.pow(e as u32))
    } else if e > EXP && least >= WORDS * 64 {
        Long::Refused
    } else {
        Long::Over
    }
}
