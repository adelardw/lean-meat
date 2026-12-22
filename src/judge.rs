//! The judge: questions for shortcuts, and a comparison that shares no code with them. In the audit build only; any
//! module may use it.
//!
//! In a correct file almost every question a shortcut is asked is true, so a shortcut that tests too little is right by
//! luck, and asking the plain rules at each "yes" shows nothing. So ask it wrong questions too: `judge_tweak` changes
//! one subterm of a term at random. Then judge each yes: `judge_same` compares two terms node by node.
//!
//!     let y = self.judge_tweak(x, 0);
//!     if shortcut(x, y) && !self.judge_same(x, y) { limit(&format!("AUDIT: .. {} {}", self.judge_show(x, 6),
//!     self.judge_show(y, 6))) }
//!
//! `judge_same` is strict: the same term, but for proof positions (`tele`'s pmask, audited in pair_tele.rs) and for
//! levels that are equal for all values. It opens no variable, `let`, beta or constant: who may say yes to such pairs
//! brings both sides to a normal form first. The one thing it shares with the shortcuts is `tele` and the levels' `eq`.
//! Loose variables are compared by number; to compare terms of different contexts put cells for them first
//! (`judge_opaque`). What these functions make are nodes of the engine: nothing that outlives the check may keep them.
#![allow(dead_code)] // for whoever needs it
use crate::heap::*;
use crate::info::inf;
use crate::kernel::*;

/// Constants met by `judge_tweak`, to put one in the place of another; and the state of the dice.
static mut POOL: ([u32; 16], u64) = ([0; 16], 0);
fn pool() -> &'static mut ([u32; 16], u64) {
    unsafe { &mut *std::ptr::addr_of_mut!(POOL) }
}

impl Kernel {
    pub(crate) fn judge_dice(&mut self) -> u32 {
        let r = &mut pool().1;
        *r = r.wrapping_mul(0x5851_F42D_4C95_7F2D).wrapping_add(0x1405_7B7E_F767_814F);
        (*r >> 33) as u32
    }
    /// Runs that share the work roll different dice.
    pub(crate) fn judge_seed(&mut self, i: u32) {
        pool().1 = (i as u64 + 1).wrapping_mul(0x9E37_79B9_7F4A_7C15);
    }
    /// n with one subterm changed. The result need not be well typed: a yes says that two terms are the same, whatever
    /// they are.
    pub(crate) fn judge_tweak(&mut self, n: u32, d: u32) -> u32 {
        let r = *nd(n);
        let z = self.judge_dice();
        let deeper = d < 12 && z % 4 != 0;
        match r.tag {
            APP | LAM | PI if deeper => {
                let (mut a, mut b) = (r.a, r.b);
                if z >> 4 & 1 == 0 {
                    a = self.judge_tweak(a, d + 1)
                } else {
                    b = self.judge_tweak(b, d + 1)
                }
                match r.tag {
                    APP => self.mk_app(a, b),
                    LAM => self.mk_lam(a, b),
                    _ => self.mk_pi(a, b),
                }
            }
            APP | LAM | PI => match z >> 4 & 7 {
                0 | 1 => self.mk_app(r.a, r.b),
                2 | 3 => self.mk_lam(r.a, r.b),
                4 | 5 => self.mk_pi(r.a, r.b),
                6 => r.a,
                _ => r.b,
            },
            BVAR => self.mk_bvar(if z >> 4 & 1 == 0 { r.a + 1 } else { r.a.saturating_sub(1) }),
            SORT => {
                let l = self.lv.mk(crate::level::LNode::Succ(r.a));
                self.mk_sort(l)
            }
            // a node of another kind that holds the same words: the author of a file chooses the numbers of names and
            // levels, so one can be a node's id (a multiple of `NU`)
            CONST
                if z >> 12 & 3 != 0
                    && r.a != 0
                    && r.a < self.ex.nfile
                    && r.b < self.ex.nfile
                    && (r.a | r.b) % NU == 0 =>
            {
                match z >> 14 & 3 {
                    0 => self.mk_lam(r.a, r.b),
                    1 => self.mk_pi(r.a, r.b),
                    2 => self.mk_proj(r.a, r.b, r.a),
                    // a variable this far out has no cell in the judge
                    _ => {
                        if r.a < 2000 {
                            self.mk_bvar(r.a)
                        } else {
                            n
                        }
                    }
                }
            }
            CONST => {
                let mut ls = self.lv.list(r.b).to_vec();
                if ls.is_empty() || z >> 4 & 3 == 0 {
                    // another constant with as many levels
                    let o = std::mem::replace(&mut pool().0[(z >> 8) as usize % 16], r.a);
                    if o == 0 || inf(o).nup != inf(r.a).nup {
                        return n;
                    }
                    let c = self.mk_const(o, r.b);
                    if r.b != 0 {
                        self.see_const(c)
                    }
                    return c;
                }
                let i = (z >> 8) as usize % ls.len();
                ls[i] = self.lv.mk(crate::level::LNode::Succ(ls[i]));
                let l = self.lv.mk_list(&ls);
                let c = self.mk_const(r.a, l);
                self.see_const(c);
                c
            }
            PROJ if deeper => {
                let c = self.judge_tweak(r.c, d + 1);
                self.mk_proj(r.a, r.b, c)
            }
            PROJ => self.mk_proj(r.a, r.b + 1, r.c),
            NAT => self.mk_nat64(z as u64),
            _ => n,
        }
    }
    /// n with one occurrence of a variable changed for another variable: one binder further in or out, or variable 0.
    pub(crate) fn judge_tweak_var(&mut self, n: u32) -> u32 {
        let r = *nd(n);
        let z = self.judge_dice();
        // down to a variable, where there is one
        let mut pick = |k: &mut Kernel, xs: &[u32]| {
            let with: Vec<usize> = (0..xs.len()).filter(|&i| nd(xs[i]).range > 0).collect();
            let i = if with.is_empty() { z as usize % xs.len() } else { with[z as usize % with.len()] };
            (i, k.judge_tweak_var(xs[i]))
        };
        match r.tag {
            BVAR => self.mk_bvar(match z % 4 {
                0 | 1 => r.a + 1,
                2 => r.a.saturating_sub(1),
                _ => 0,
            }),
            APP | LAM | PI => {
                let (i, m) = pick(self, &[r.a, r.b]);
                let (a, b) = if i == 0 { (m, r.b) } else { (r.a, m) };
                match r.tag {
                    APP => self.mk_app(a, b),
                    LAM => self.mk_lam(a, b),
                    _ => self.mk_pi(a, b),
                }
            }
            PROJ => {
                let c = self.judge_tweak_var(r.c);
                self.mk_proj(r.a, r.b, c)
            }
            _ => n,
        }
    }
    /// The spine n with one of its arguments tweaked.
    pub(crate) fn judge_tweak_arg(&mut self, n: u32) -> u32 {
        let k = nargs(n) as u32;
        if k == 0 {
            return n;
        }
        let i = self.judge_dice() % k;
        let (h, mut args) = self.spine(n);
        args[i as usize] = self.judge_tweak(args[i as usize], 0);
        self.mk_apps(h, &args)
    }
    /// n with variable i of the context (from `up` on) as an opaque cell.
    pub(crate) fn judge_opaque(&mut self, n: u32, up: u32) -> u32 {
        let k = self.ex.loose(n);
        if k == 0 {
            return n;
        }
        let s = self.mk_sort(0);
        let vs: Vec<u32> = (0..k).rev().map(|i| self.mk_cell(s, up + i + 1, 0)).collect();
        self.instantiate_rev(n, &vs)
    }
    pub(crate) fn judge_same(&mut self, a: u32, b: u32) -> bool {
        self.judge_pair(a, b, &mut IdSet::default())
    }
    fn judge_pair(&mut self, a: u32, b: u32, seen: &mut IdSet<(u32, u32)>) -> bool {
        if a == b || !seen.insert((a, b)) {
            return true;
        }
        let (p, q) = (nd(a), nd(b));
        if p.tag != q.tag {
            return false;
        }
        match p.tag {
            SORT => self.lv.eq(p.a, q.a),
            CONST => p.a == q.a && self.lv.eq_lists(p.b, q.b),
            APP => {
                let ((f, xs), (g, ys)) = (self.spine(a), self.spine(b));
                if xs.len() != ys.len() || !self.judge_pair(f, g, seen) {
                    return false;
                }
                let mask = if nd(f).tag == CONST { self.tele(nd(f).a).pmask } else { 0 };
                (0..xs.len()).all(|i| i < 64 && mask >> i & 1 != 0 || self.judge_pair(xs[i], ys[i], seen))
            }
            LAM | PI => self.judge_pair(p.a, q.a, seen) && self.judge_pair(p.b, q.b, seen),
            LET => {
                self.judge_pair(p.a, q.a, seen) && self.judge_pair(p.b, q.b, seen) && self.judge_pair(p.c, q.c, seen)
            }
            PROJ => p.a == q.a && p.b == q.b && self.judge_pair(p.c, q.c, seen),
            _ => false,
        }
    }
    /// The beta normal form of n (nothing else is opened, `let` neither). None: more work than `fuel`.
    pub(crate) fn judge_beta(&mut self, n: u32, fuel: &mut u32) -> Option<u32> {
        if *fuel == 0 {
            return None;
        }
        *fuel -= 1;
        let r = *nd(n);
        Some(match r.tag {
            APP => {
                let (h, mut args) = self.spine(n);
                let mut h = self.judge_beta(h, fuel)?;
                let mut i = 0;
                while i < args.len() && nd(h).tag == LAM {
                    h = self.instantiate_rev(nd(h).b, &[args[i]]);
                    i += 1;
                }
                if i > 0 {
                    let m = self.mk_apps(h, &args[i..]);
                    return self.judge_beta(m, fuel);
                }
                for a in args.iter_mut() {
                    *a = self.judge_beta(*a, fuel)?
                }
                self.mk_apps(h, &args)
            }
            LAM => {
                let a = self.judge_beta(r.a, fuel)?;
                let b = self.judge_beta(r.b, fuel)?;
                self.mk_lam(a, b)
            }
            PI => {
                let a = self.judge_beta(r.a, fuel)?;
                let b = self.judge_beta(r.b, fuel)?;
                self.mk_pi(a, b)
            }
            LET => {
                let a = self.judge_beta(r.a, fuel)?;
                let b = self.judge_beta(r.b, fuel)?;
                let c = self.judge_beta(r.c, fuel)?;
                self.mk_let(a, b, c)
            }
            PROJ => {
                let c = self.judge_beta(r.c, fuel)?;
                self.mk_proj(r.a, r.b, c)
            }
            _ => n,
        })
    }
    /// n with every variable from d on lowered by one; none is d itself.
    pub(crate) fn judge_lower(&mut self, n: u32, d: u32) -> u32 {
        let r = *nd(n);
        if r.range as u32 <= d {
            return n;
        }
        match r.tag {
            BVAR => self.mk_bvar(r.a - 1),
            APP => {
                let a = self.judge_lower(r.a, d);
                let b = self.judge_lower(r.b, d);
                self.mk_app(a, b)
            }
            LAM => {
                let a = self.judge_lower(r.a, d);
                let b = self.judge_lower(r.b, d + 1);
                self.mk_lam(a, b)
            }
            PI => {
                let a = self.judge_lower(r.a, d);
                let b = self.judge_lower(r.b, d + 1);
                self.mk_pi(a, b)
            }
            LET => {
                let a = self.judge_lower(r.a, d);
                let b = self.judge_lower(r.b, d);
                let c = self.judge_lower(r.c, d + 1);
                self.mk_let(a, b, c)
            }
            PROJ => {
                let c = self.judge_lower(r.c, d);
                self.mk_proj(r.a, r.b, c)
            }
            _ => n,
        }
    }
    pub(crate) fn judge_show(&self, n: u32, d: u32) -> String {
        let r = nd(n);
        if d == 0 {
            return "..".into();
        }
        match r.tag {
            APP => format!("({} {})", self.judge_show(r.a, d - 1), self.judge_show(r.b, d - 1)),
            CONST => format!("{}.{:?}", self.nm.show(r.a), self.lv.list(r.b)),
            PI | LAM => format!("[{} . {}]", self.judge_show(r.a, d - 1), self.judge_show(r.b, d - 1)),
            BVAR => format!("#{}", r.a),
            CELL => format!("x{}", r.b),
            SORT => format!("Sort{}", r.a),
            t => format!("<{t} {} {} {}>", r.a, r.b, r.c),
        }
    }
}
