//! The native operations whose result can be longer than what they are given: powers, shifts to the left, products, sums and
//! successors. Three answers are told apart: computed, refused by Lean's kernel, and not computed though it may be right
//! in another version. Lean's limits are measured on `leanchecker` 4.38.0-rc1, asked as a black box.
use crate::nat::Nat;

/// Lean's kernel refuses a power or a shift by so much or more, whatever the base of the power (0 shifted is 0 all the
/// same).
const COUNT: u64 = 1 << 32;
/// Lean's kernel refuses a number of more words (of 64 bits): 128 MB.
pub const WORDS: u64 = 1 << 24;

pub enum Long {
    Is(Nat),
    /// Lean's kernel refuses the operation, and with it the declaration that needs it, whatever the number is good for.
    Refused,
    /// The same, but by a rough estimate of the length: another version may compute it. No file is rejected any more:
    /// "different" may come from here (`Exprs::unknown`).
    Over,
}

/// A number that is made has to fit, whatever makes it.
pub fn made(v: Nat) -> Long {
    if v.bits().div_ceil(64) <= WORDS {
        Long::Is(v)
    } else {
        Long::Refused
    }
}
pub fn mul(a: &Nat, b: &Nat) -> Long {
    if a.bits() + b.bits() > WORDS * 64 + 1 && !a.is_zero() && !b.is_zero() {
        return Long::Refused;
    }
    made(a.mul(b))
}
pub fn shl(a: &Nat, b: &Nat) -> Long {
    if a.is_zero() {
        return Long::Is(Nat::from_u64(0));
    }
    let Some(s) = b.to_u64().filter(|&s| s < COUNT) else { return Long::Refused };
    // Lean's kernel makes room for one word more than the shorter results need
    if a.bits().div_ceil(64) + s / 64 + 1 <= WORDS {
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
    // Lean's kernel takes the base's words for each factor. The result has more bits than (n - 1) * e
    if n.div_ceil(64).saturating_mul(e) <= WORDS {
        Long::Is(a.pow(e as u32))
    } else if (n - 1).saturating_mul(e) >= WORDS * 64 {
        Long::Refused
    } else {
        Long::Over
    }
}
