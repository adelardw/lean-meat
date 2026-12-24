//! Wrong questions for the engine, in the audit build only.
//!
//! In a correct file every question the walk asks is true, so an engine that says yes too easily is right there by
//! luck. Here each question brings others along that are most often false, and the plain rules judge every yes
//! (`audit_nodes`, `audit_eq`) and every no:
//!  - crossed: one side with a side of an earlier question that has the same head;
//!  - swapped: one subterm replaced by another term of the same type, so that the question stays well typed; under
//!    binders too;
//!  - levels: a level parameter replaced through the whole term, as a node and as a substitution of the closure's
//!    environment;
//!  - environments: one node read in two environments that differ in one variable, then the same environment number
//!    with other contents.
//!  - arithmetic: small expressions over numbers and variables, against their value by the plain rules, that value plus
//!    one, or each other.
//!  - special: two proofs of two propositions; K where the index may be another; a structure rebuilt with one field of
//!    another one; two new variables of one type; a function against the expansion of another, or over another domain;
//!    one constant applied to new variables, the second time others from one argument on, or under other levels; two
//!    fields of one term; texts of one length.
//! They run on the engine's own memos, between the real questions, as the walk's questions do. The fronts for types and
//! weak head forms are compared with the plain ones. `LKE_ASK=n`: about n questions for each of the walk's (default 2,
//! 0 none); `LKE_AUDIT_PART` picks declarations.
use crate::clo::*;
use crate::engine::*;
use crate::engine_inst::e_arg;
use crate::heap::*;
use crate::info::*;
use crate::kernel::*;
use crate::level::LNode;

/// What `limit` throws while a question of this file runs, back to where it was asked: a limit is no reason to end an
/// audit.
pub struct Dropped;
thread_local! { pub static MADE_UP: std::cell::Cell<bool> = const { std::cell::Cell::new(false) } }
/// Room for one question: nodes, stack. No question is asked when the engine has this many nodes already, or when the
/// questions since its nodes were dropped last have made this many: the table is for the file's own questions.
const ROOM: u32 = 400_000;
const STACK: usize = 64 << 20;
const FULL: u32 = 45_000_000;
const TOGETHER: u32 = 10_000_000;

#[derive(Default)]
pub struct Ask {
    pub on: bool,
    /// the engine's nodes may go up to here now
    pub room: u32,
    made: u32,
    rate: Option<u32>,
    rng: u64,
    era: u32,
    ring: Vec<u32>,
    by_type: IdMap<u32, Vec<u32>>,
    /// keys of by_type that are types of functions, and types with structure eta
    funs: Vec<u32>,
    structs: Vec<u32>,
    /// asked, yes, no, no answer of the engine, no answer of the plain rules, engine says no and the plain rules yes;
    /// for each kind
    pub count: [[u64; 6]; KINDS],
    /// questions dropped at a limit, or never asked because there was no room
    dropped: u64,
    /// questions of the audit that met a number which Lean's kernel refuses: about made-up terms, about those of the file
    pub long: [u64; 2],
    no_room: u64,
    shown: u32,
}
const KINDS: usize = 16;
const NAMES: [&str; KINDS] = [
    "crossed",
    "swapped",
    "levels",
    "ls",
    "slot",
    "slot again",
    "same",
    "arith",
    "proofs",
    "k",
    "fields",
    "new",
    "eta",
    "args",
    "two fields",
    "text",
];
const KEEP: usize = 64;
const STEPS: u64 = 20_000;

impl Ask {
    pub fn report(&self) {
        for (k, c) in self.count.iter().enumerate() {
            if c[0] != 0 {
                eprintln!(
                    "ask: {:10} asked {} yes {} no {} engine without answer {} judge without answer {} no but equal {}",
                    NAMES[k], c[0], c[1], c[2], c[3], c[4], c[5]
                )
            }
        }
        if self.dropped + self.no_room != 0 {
            eprintln!("ask: {} dropped at a limit, {} not asked: too many terms", self.dropped, self.no_room)
        }
        if self.long != [0; 2] {
            eprintln!(
                "audit: a number that Lean's kernel refuses was met by the plain rules alone in {} questions about made-up terms, {} about terms of the file",
                self.long[0], self.long[1]
            )
        }
    }
}

impl Kernel {
    fn ask_dice(&mut self, n: u32) -> u32 {
        let r = &mut self.en.ask.rng;
        *r = r.wrapping_mul(0x5851_F42D_4C95_7F2D).wrapping_add(0x1405_7B7E_F767_814F);
        ((*r >> 33) as u32) % n
    }
    fn ask_force(&mut self, x: Cl) -> R<u32> {
        self.plain_force(x, &mut Default::default())
    }
    /// After an answer of `conv`. The caller's environments stay as they are.
    pub fn ask_wrong(&mut self, x: Cl, y: Cl) {
        if self.en.ask.on || self.en.judge || self.audit_skip() {
            return;
        }
        let rate = *self
            .en
            .ask
            .rate
            .get_or_insert_with(|| std::env::var("LKE_ASK").ok().map_or(2, |s| s.parse().expect("LKE_ASK=n")));
        if rate == 0 {
            return;
        }
        if self.en.ask.era != self.ex.era {
            self.en.ask.era = self.ex.era;
            self.en.ask.ring.clear();
            self.en.ask.by_type.clear();
            self.en.ask.funs.clear();
            self.en.ask.structs.clear();
            self.en.ask.made = 0
        }
        let had = self.ex.neng;
        if self.ex.made() > FULL || self.en.ask.made > TOGETHER {
            self.en.ask.no_room += rate as u64;
            return;
        }
        self.en.ask.on = true;
        self.en.ask.room = had + id_of(ROOM);
        let (s, t, full) = (self.cl.stop, self.cl.etop, self.cl.full);
        if let (Ok(a), Ok(b)) = (self.ask_force(x), self.ask_force(y)) {
            let d =
                std::mem::replace(&mut self.depth, (self.cl.chain.len() as u32).max(nd(a).cell.max(nd(b).cell) as u32));
            for n in [a, b] {
                for _ in 0..2 {
                    self.ask_learn(n)
                }
            }
            for _ in 0..rate {
                self.ask_made_up(|k| k.ask_one(x, y, a, b))
            }
            let ring = &mut self.en.ask.ring;
            if ring.len() < KEEP {
                ring.push(a);
                ring.push(b)
            } else {
                let i = self.ask_dice(KEEP as u32) as usize;
                self.en.ask.ring[i] = a
            }
            self.depth = d;
        }
        self.cl.stop = s;
        self.cl.etop = t;
        self.cl.full = full;
        self.en.ask.made += number_of(self.ex.neng - had);
        self.en.ask.on = false;
    }
    fn ask_one(&mut self, x: Cl, y: Cl, a: u32, b: u32) {
        match self.ask_dice(12) {
            8 => self.ask_arith(),
            9.. => self.ask_special(),
            0 | 1 => self.ask_crossed(a),
            2 | 3 | 4 => {
                let n = if self.ask_dice(2) == 0 { a } else { b };
                let o = if self.ask_dice(2) == 0 { a } else { b };
                if let Some(m) = self.ask_swap(n, 0) {
                    if m != n && self.ask_typed(m) {
                        self.ask_nodes(1, o, m)
                    }
                }
            }
            5 => self.ask_levels(a),
            _ => {
                let z = if self.ask_dice(2) == 0 { x } else { y };
                self.ask_env(z)
            }
        }
    }
    /// Runs f with little room; at a limit f is dropped, and all that it changed for its own time is as before.
    pub fn ask_made_up(&mut self, f: impl FnOnce(&mut Kernel)) {
        let (s, t, full) = (self.cl.stop, self.cl.etop, self.cl.full);
        let (d, st, ms, j) = (self.depth, self.steps, self.max_steps, self.en.judge);
        let (sp, stack) = (self.en.sp_min, self.max_stack);
        let notes = self.en.passed.len();
        let here = sp_now();
        self.en.sp_min = sp.max(here.saturating_sub(STACK));
        crate::engine_loop::loop_stack(self.en.sp_min);
        self.max_stack = stack.min(self.stack_base.saturating_sub(here) + STACK);
        self.en.ask.room = self.ex.neng + id_of(ROOM);
        MADE_UP.set(true);
        let keeps = crate::level::KEEPS.get();
        let standing = self.standing();
        let r = self.aside(|k| k.unfilled(|k| std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| f(k)))));
        MADE_UP.set(false);
        crate::level::KEEPS.set(keeps);
        if let Err(e) = r {
            // a panic of another kind is a bug
            if !e.is::<Dropped>() {
                std::panic::resume_unwind(e)
            }
            self.en.ask.dropped += 1;
            // dropped in the middle of a search for a field: its notes are nobody's (`e_begin` asks for that)
            self.en.passed.truncate(notes);
            standing(self)
        }
        (self.cl.stop, self.cl.etop, self.cl.full) = (s, t, full);
        (self.depth, self.steps, self.max_steps, self.en.judge) = (d, st, ms, j);
        (self.en.sp_min, self.max_stack) = (sp, stack);
        crate::engine_loop::loop_stack(sp);
    }
    /// The plain rules about the terms ns, with few steps; None: no answer. Their new variables are numbered above
    /// every variable of the terms: a made-up term may hold one from another question, and a binder opened with that
    /// one would teach the judge what is false.
    fn ask_plain<T>(&mut self, ns: &[u32], f: impl FnOnce(&mut Kernel) -> R<T>) -> Option<T> {
        let (steps, max, j) = (self.steps, self.max_steps, std::mem::replace(&mut self.en.judge, true));
        let d = self.depth;
        self.depth = ns.iter().fold(d.max(self.cl.chain.len() as u32), |m, &n| m.max(nd(n).cell as u32));
        self.max_steps = self.steps + STEPS;
        let r = self.aside(f);
        self.en.judge = j;
        self.steps = steps;
        self.max_steps = max;
        self.depth = d;
        r.ok()
    }
    fn ask_type(&mut self, n: u32) -> Option<u32> {
        self.ask_plain(&[n], |k| k.infer(n, false))
    }
    /// A swapped term can be ill typed, where another part's type depends on the one that was replaced: such questions
    /// say nothing.
    fn ask_typed(&mut self, n: u32) -> bool {
        self.ask_plain(&[n], |k| k.infer(n, true)).is_some()
    }
    /// Subterms without loose variables, by their type.
    fn ask_learn(&mut self, n: u32) {
        let mut x = n;
        for _ in 0..12 {
            let r = *nd(x);
            if r.range == 0 && matches!(r.tag, APP | CONST | CELL | PROJ | LAM | NAT | STR) {
                if let Some(t) = self.ask_type(x) {
                    let i = self.ask_dice(16) as usize;
                    let h = nd(nd(t).head);
                    let (fun, st) = (
                        nd(t).tag == PI,
                        h.tag == CONST
                            && inf(h.a).kind == K_IND
                            && inf(h.a).flags & I_ETA != 0
                            && nargs(t) == inf(h.a).np as usize,
                    );
                    if (fun || st) && !self.en.ask.by_type.contains_key(&t) {
                        let j = self.ask_dice(256) as usize;
                        let l = if fun { &mut self.en.ask.funs } else { &mut self.en.ask.structs };
                        if l.len() < 256 {
                            l.push(t)
                        } else {
                            l[j] = t
                        }
                    }
                    let v = self.en.ask.by_type.entry(t).or_default();
                    if !v.contains(&x) {
                        if v.len() < 16 {
                            v.push(x)
                        } else {
                            v[i] = x
                        }
                    }
                }
            }
            x = match r.tag {
                APP => {
                    if self.ask_dice(3) == 0 {
                        r.a
                    } else {
                        r.b
                    }
                }
                PROJ => r.c,
                _ => return,
            };
            if nd(x).range != 0 {
                return;
            }
        }
    }
    /// Another term of the type of n.
    fn ask_other(&mut self, n: u32) -> Option<u32> {
        let t = self.ask_type(n)?;
        let l = self.en.ask.by_type.get(&t)?.len() as u32;
        if l == 0 {
            return None;
        }
        let i = self.ask_dice(l) as usize;
        let m = self.en.ask.by_type[&t][i];
        // a large literal under an operation that is not verified yet is unfolded step by step
        if m == n || nd(m).tag == NAT && Exprs::small(nd(m)).map_or(true, |v| v > 1000) {
            None
        } else {
            Some(m)
        }
    }
    /// n with one subterm replaced by another one of the same type.
    fn ask_swap(&mut self, n: u32, d: u32) -> Option<u32> {
        let r = *nd(n);
        if d > 14 {
            return None;
        }
        if d > 0 && self.ask_dice(4) == 0 {
            return self.ask_other(n);
        }
        let first = self.ask_dice(3) == 0;
        Some(match r.tag {
            APP if first => {
                let f = self.ask_swap(r.a, d + 1)?;
                self.mk_app(f, r.b)
            }
            APP => {
                let x = self.ask_swap(r.b, d + 1)?;
                self.mk_app(r.a, x)
            }
            PROJ => {
                let x = self.ask_swap(r.c, d + 1)?;
                self.mk_proj(r.a, r.b, x)
            }
            PI if first && nd(r.b).range == 0 => {
                let f = self.ask_swap(r.a, d + 1)?;
                self.mk_pi(f, r.b)
            }
            LAM | PI => {
                let v = self.open(r.a);
                let b = self.instantiate(r.b, v);
                // the variable itself may take the place of a term of its type
                let t = r.a;
                self.en.ask.by_type.entry(t).or_default().push(v);
                let m = self.ask_swap(b, d + 1);
                self.en.ask.by_type.get_mut(&t).unwrap().retain(|&x| x != v);
                self.depth -= 1;
                self.bind(&[v], m?, r.tag == PI)
            }
            CONST | CELL | NAT if d > 0 => self.ask_other(n)?,
            _ => return None,
        })
    }
    /// An expression over Nat (d levels of operations). Its leaves: small literals and variables, or (`big`) literals
    /// of all sizes. Not both: a variable plus 2^60 is 2^60 successors for every checker.
    fn ask_expr(&mut self, d: u32, big: bool) -> u32 {
        let nat = self.mk_const(self.pre.nat, 0);
        if d == 0 || self.ask_dice(4) == 0 {
            return match self.ask_dice(8) {
                0 => self.mk_const(self.pre.nat_zero, 0),
                1 | 2 if big => {
                    let k = 60 + self.ask_dice(8) as u64;
                    self.mk_nat(crate::nat::Nat::from_u64(1).shl(k))
                }
                1..=3 if !big => {
                    let k = self.depth + self.ask_dice(2);
                    self.mk_cell(nat, k, 0)
                }
                _ => {
                    let k = self.ask_dice(5) as u64;
                    self.mk_nat64(k)
                }
            };
        }
        let x = self.ask_expr(d - 1, big);
        if self.ask_dice(4) == 0 {
            let f = self.mk_const(self.pre.nat_succ, 0);
            return self.mk_app(f, x);
        }
        use crate::prelude::Op::*;
        let ops: Vec<u32> = {
            let mut v: Vec<_> = self
                .pre
                .ops
                .iter()
                .filter(|x| {
                    matches!(x.1, Add | Sub | Mul | Div | Mod | Gcd | Land | Lor | Xor | ShiftLeft | ShiftRight | Pow)
                })
                .map(|x| *x.0)
                .collect();
            v.sort();
            v
        };
        if ops.is_empty() {
            return x;
        }
        let f = ops[self.ask_dice(ops.len() as u32) as usize];
        let y = if matches!(self.pre.ops[&f], Pow | ShiftLeft) {
            let k = self.ask_dice(5) as u64;
            self.mk_nat64(k)
        } else {
            self.ask_expr(d - 1, big)
        };
        let f = self.mk_const(f, 0);
        self.mk_apps(f, &[x, y])
    }
    /// x with its j-th literal changed so that an operation that forgets high bits, or a literal it should look at,
    /// sees no difference.
    fn ask_other_lit(&mut self, x: u32, j: &mut u32, big: bool) -> u32 {
        let r = *nd(x);
        match r.tag {
            APP => {
                let f = self.ask_other_lit(r.a, j, big);
                let y = self.ask_other_lit(r.b, j, big);
                self.mk_app(f, y)
            }
            NAT => {
                *j = j.wrapping_sub(1);
                if *j != u32::MAX {
                    return x;
                }
                let v = self.ex.natval(x);
                let k = if big { [0, 0, 6, 32, 64][self.ask_dice(5) as usize] } else { 0 };
                self.mk_nat(v.add(&crate::nat::Nat::from_u64(1).shl(k)))
            }
            _ => x,
        }
    }
    /// Two expressions that differ in one literal; or a value and the value its last 64 bits have.
    fn ask_near(&mut self, big: bool) {
        let x = self.ask_expr(2, big);
        let mut j = self.ask_dice(4);
        let y = self.ask_other_lit(x, &mut j, big);
        let d = self.depth;
        self.depth = d + 2;
        let v = self.ask_plain(&[x], |k| k.whnf(x));
        self.depth = d;
        if y != x {
            // a closed power or shift with a large exponent has no value: nobody can say anything
            let z = if self.ask_dice(2) == 0 { v.unwrap_or(x) } else { x };
            self.ask_nodes(7, y, z);
        }
        let Some(v) = v else { return };
        if nd(v).tag == NAT && nd(v).c != 0 {
            let l = crate::nat::Nat::from_u64(1).shl(64);
            let m = self.ex.natval(v).div_mod(&l).1;
            let m = self.mk_nat(m);
            self.ask_nodes(7, x, m)
        }
    }
    fn ask_arith(&mut self) {
        if !self.pre.nat_ok {
            return;
        }
        if self.ask_dice(2) == 0 {
            let big = self.ask_dice(2) == 0;
            return self.ask_near(big);
        }
        let big = self.ask_dice(2) == 0;
        let mut x = self.ask_expr(2, big);
        let two = self.ask_expr(2, big);
        // now and then a comparison of two expressions
        use crate::prelude::Op::*;
        let tests: Vec<u32> = {
            let mut v: Vec<_> = self.pre.ops.iter().filter(|x| matches!(x.1, Beq | Ble)).map(|x| *x.0).collect();
            v.sort();
            v
        };
        let test = self.pre.bool_ok && !tests.is_empty() && self.ask_dice(3) == 0;
        if test {
            let f = tests[self.ask_dice(tests.len() as u32) as usize];
            let f = self.mk_const(f, 0);
            x = self.mk_apps(f, &[x, two])
        }
        let d = self.depth;
        self.depth = d + 2;
        let v = self.ask_plain(&[x], |k| k.whnf(x));
        self.depth = d;
        let Some(v) = v else { return };
        let y = if test {
            let b = if self.ask_dice(2) == 0 { self.pre.bool_true } else { self.pre.bool_false };
            if self.ask_dice(3) == 0 {
                v
            } else {
                self.mk_const(b, 0)
            }
        } else {
            match self.ask_dice(3) {
                0 => v,
                1 => {
                    let f = self.mk_const(self.pre.nat_succ, 0);
                    self.mk_app(f, v)
                }
                _ => two,
            }
        };
        self.ask_nodes(7, x, y)
    }
    fn ask_one_of(&mut self, l: &[u32]) -> Option<u32> {
        if l.is_empty() {
            None
        } else {
            let i = self.ask_dice(l.len() as u32) as usize;
            Some(l[i])
        }
    }
    /// A term of type t that was met.
    fn ask_term(&mut self, t: u32) -> Option<u32> {
        let v = self.en.ask.by_type.get(&t)?.clone();
        self.ask_one_of(&v)
    }
    fn ask_eq(&mut self) -> Option<(u32, u32)> {
        let eq = self.pre.eq;
        if !self.pre.nat_ok || inf(eq).kind != K_IND || inf(eq).flags & I_K == 0 || inf(eq).nup != 1 || inf(eq).np != 2
        {
            return None;
        }
        let one = self.lv.mk(LNode::Succ(0));
        let ls = self.lv.mk_list(&[one]);
        Some((self.mk_const(eq, ls), one))
    }
    /// A proposition: one that was met, or an equation between numbers.
    fn ask_prop(&mut self) -> Option<u32> {
        if self.ask_dice(2) == 0 {
            let p = self.mk_sort(0);
            if let Some(x) = self.ask_term(p) {
                return Some(x);
            }
        }
        let (eq, _) = self.ask_eq()?;
        let nat = self.mk_const(self.pre.nat, 0);
        let (x, y) = (self.ask_expr(1, false), self.ask_expr(1, false));
        Some(self.mk_apps(eq, &[nat, x, y]))
    }
    fn ask_special(&mut self) {
        // new variables: numbers d and d + 1 inside expressions, d + 2 and more here; the plain rules begin above them
        let d = self.depth;
        let k = self.ask_dice(9) as usize;
        let q = match k {
            0 => self.ask_proofs(d),
            1 => self.ask_k(d),
            2 => self.ask_fields(d),
            3 => self.ask_new(d),
            4 => self.ask_eta(d),
            6 => self.ask_two_fields(d),
            7 => self.ask_text(),
            _ => self.ask_args(d),
        };
        let k = k.min(if k == 8 { 5 } else { k });
        self.depth = d + 60;
        if let Some((x, y)) = q {
            if self.ask_typed(x) && self.ask_typed(y) {
                self.ask_nodes(8 + k, x, y)
            }
        }
        self.depth = d;
    }
    fn ask_proofs(&mut self, d: u32) -> Option<(u32, u32)> {
        let (p, q) = (self.ask_prop()?, self.ask_prop()?);
        Some((self.mk_cell(p, d + 2, 0), self.mk_cell(q, d + 3, 0)))
    }
    /// Eq.rec (motive: Nat) m, the major premise a variable h : a = b, against m: equal when a and b are.
    fn ask_k(&mut self, d: u32) -> Option<(u32, u32)> {
        let (eq, one) = self.ask_eq()?;
        let rec = self.nm.dotted("Eq.rec");
        if inf(rec).kind != K_REC || inf(rec).nup != 2 {
            return None;
        }
        let nat = self.mk_const(self.pre.nat, 0);
        let (a, b, m) = (self.ask_expr(1, false), self.ask_expr(1, false), self.ask_expr(1, false));
        let v = self.mk_bvar(0);
        let t = self.mk_apps(eq, &[nat, a, v]);
        let mot = self.mk_lam(t, nat);
        let mot = self.mk_lam(nat, mot);
        let t = self.mk_apps(eq, &[nat, a, b]);
        let h = self.mk_cell(t, d + 2, 0);
        let ls = self.lv.mk_list(&[one, one]);
        let r = self.mk_const(rec, ls);
        Some((self.mk_apps(r, &[nat, a, mot, m, b, h]), m))
    }
    /// A term of a structure, against the constructor over its fields, one of them taken from another term.
    fn ask_fields(&mut self, d: u32) -> Option<(u32, u32)> {
        let l = self.en.ask.structs.clone();
        let t = self.ask_one_of(&l)?;
        let (x, y) =
            (self.ask_term(t)?, if self.ask_dice(2) == 0 { self.mk_cell(t, d + 2, 0) } else { self.ask_term(t)? });
        let h = nd(nd(t).head);
        let (s, c) = (h.a, inf(h.a).ind);
        let nf = inf(c).nf as u32;
        let mut r = self.mk_const(c, h.b);
        for i in 0..nargs(t) {
            r = self.mk_app(r, e_arg(t, nargs(t), i))
        }
        let j = self.ask_dice(nf + 1);
        for i in 0..nf {
            let p = self.mk_proj(s, i, if i == j { y } else { x });
            r = self.mk_app(r, p)
        }
        Some((x, r))
    }
    /// Two new variables of one type: equal only when it is a proposition or has one value.
    fn ask_new(&mut self, d: u32) -> Option<(u32, u32)> {
        let l = if self.ask_dice(3) != 0 { self.en.ask.structs.clone() } else { self.en.ask.funs.clone() };
        let t = self.ask_one_of(&l)?;
        let u = if self.ask_dice(3) == 0 { self.ask_one_of(&l)? } else { t };
        let (x, y) = (self.mk_cell(t, d + 2, 0), self.mk_cell(u, d + 3, 0));
        // a type with one value: the value as the constructor writes it
        let h = nd(nd(t).head);
        if u != t && nd(t).tag != PI && self.ask_dice(2) == 0 {
            let c = inf(h.a).ind;
            let mut r = self.mk_const(c, h.b);
            for i in 0..nargs(t) {
                r = self.mk_app(r, e_arg(t, nargs(t), i))
            }
            for i in 0..inf(c).nf as u32 {
                let p = self.mk_proj(h.a, i, x);
                r = self.mk_app(r, p)
            }
            return Some((r, y));
        }
        Some((x, y))
    }
    /// c x1 .. xk against c y1 .. yk, all of them new variables: y is x up to one place, and after it wherever the type
    /// is still the same.
    fn ask_args(&mut self, d: u32) -> Option<(u32, u32)> {
        // a constant from a term that was met: at its head, or at the head of one of its parts
        let l = self.en.ask.ring.len() as u32;
        if l == 0 {
            return None;
        }
        let i = self.ask_dice(l) as usize;
        let mut n = self.en.ask.ring[i];
        for _ in 0..self.ask_dice(6) {
            let r = nd(n);
            n = match r.tag {
                APP => {
                    if self.ask_dice(2) == 0 {
                        r.a
                    } else {
                        r.b
                    }
                }
                PROJ => r.c,
                LAM | PI => {
                    if self.ask_dice(2) == 0 {
                        r.a
                    } else {
                        r.b
                    }
                }
                _ => break,
            }
        }
        let h = nd(n).head;
        if nd(h).tag != CONST {
            return None;
        }
        let mut g = h;
        if nd(h).b != 0 && self.ask_dice(3) == 0 {
            let mut ls = self.lv.list(nd(h).b).to_vec();
            let i = self.ask_dice(ls.len() as u32) as usize;
            ls[i] = self.lv.mk(LNode::Succ(ls[i]));
            let l = self.lv.mk_list(&ls);
            g = self.mk_const(nd(h).a, l);
        }
        let (mut t, mut u) = (self.ask_type(h)?, self.ask_type(g)?);
        let (mut x, mut y) = (h, g);
        let mut k = 0;
        while nd(t).tag == PI && nd(u).tag == PI {
            t = nd(t).b;
            u = nd(u).b;
            k += 1
        }
        if k == 0 || k > 20 {
            return None;
        }
        (t, u) = (self.ask_type(h)?, self.ask_type(g)?);
        let at = if g != h { k } else { self.ask_dice(k) };
        // now and then not all arguments
        let k = if self.ask_dice(4) == 0 { 1 + self.ask_dice(k) } else { k };
        for i in 0..k {
            let (a, b) = (nd(t).a, nd(u).a);
            let v = self.mk_cell(a, d + 2 + i, 0);
            let w = if i != at && a == b { v } else { self.mk_cell(b, d + 30 + i, 0) };
            (x, y) = (self.mk_app(x, v), self.mk_app(y, w));
            (t, u) = (self.instantiate(nd(t).b, v), self.instantiate(nd(u).b, w));
        }
        Some((x, y))
    }
    fn ask_two_fields(&mut self, d: u32) -> Option<(u32, u32)> {
        let l = self.en.ask.structs.clone();
        let t = self.ask_one_of(&l)?;
        let h = nd(nd(t).head);
        let nf = inf(inf(h.a).ind).nf as u32;
        if nf < 2 {
            return None;
        }
        let x = self.mk_cell(t, d + 2, 0);
        let i = self.ask_dice(nf);
        let j = (i + 1 + self.ask_dice(nf - 1)) % nf;
        Some((self.mk_proj(h.a, i, x), self.mk_proj(h.a, j, x)))
    }
    fn ask_text(&mut self) -> Option<(u32, u32)> {
        let l = ["", "a", "b", "ab", "ba", "a\0", "\u{e9}", "\u{1f600}"];
        let (i, j) = (self.ask_dice(8) as usize, self.ask_dice(8) as usize);
        if self.pre.bytes_ok && self.ask_dice(2) == 0 {
            return Some((self.mk_bytes(l[i].as_bytes()), self.mk_bytes(l[j].as_bytes())));
        }
        if !self.pre.string_ok {
            return None;
        }
        Some((self.mk_str(l[i]), self.mk_str(l[j])))
    }
    fn ask_eta(&mut self, d: u32) -> Option<(u32, u32)> {
        let v = self.mk_bvar(0);
        if self.ask_dice(3) == 0 {
            // f : A -> PUnit against fun x : B => unit: every value is equal, the domains are not
            let (u, i) = (self.nm.dotted("PUnit"), self.nm.dotted("PUnit.unit"));
            if inf(u).kind != K_IND || inf(u).ind != i || inf(u).nup != 1 {
                return None;
            }
            let one = self.lv.mk(LNode::Succ(0));
            let ls = self.lv.mk_list(&[one]);
            let sort = self.mk_sort(one);
            let (a, b) = (self.ask_term(sort)?, self.ask_term(sort)?);
            let (u, i) = (self.mk_const(u, ls), self.mk_const(i, ls));
            let f = self.mk_pi(a, u);
            return Some((self.mk_cell(f, d + 2, 0), self.mk_lam(b, i)));
        }
        if self.pre.nat_ok && self.ask_dice(3) == 0 {
            // k v against fun x => k x x, where v has the number the new variable would get if only one side were
            // looked at
            let nat = self.mk_const(self.pre.nat, 0);
            let t = self.mk_pi(nat, nat);
            let t = self.mk_pi(nat, t);
            let (k, w) = (self.mk_cell(t, d + 2, 0), self.mk_cell(nat, d + 3, 0));
            let b = self.mk_apps(k, &[v, v]);
            return Some((self.mk_app(k, w), self.mk_lam(nat, b)));
        }
        let l = self.en.ask.funs.clone();
        let t = self.ask_one_of(&l)?;
        let (f, g) =
            (self.ask_term(t)?, if self.ask_dice(2) == 0 { self.mk_cell(t, d + 2, 0) } else { self.ask_term(t)? });
        let b = self.mk_app(g, v);
        Some((f, self.mk_lam(nd(t).a, b)))
    }
    fn ask_crossed(&mut self, a: u32) {
        let l = self.en.ask.ring.len() as u32;
        if l == 0 {
            return;
        }
        let i = self.ask_dice(l);
        // the first from i on with the same head
        let h = nd(nd(a).head);
        for j in 0..l {
            let b = self.en.ask.ring[((i + j) % l) as usize];
            let g = nd(nd(b).head);
            if b != a && g.tag == h.tag && (h.tag != CONST || g.a == h.a) {
                return self.ask_nodes(0, a, b);
            }
        }
    }
    /// One question about two nodes, both ways of asking.
    fn ask_nodes(&mut self, kind: usize, a: u32, b: u32) {
        let c = |n| Cl { n, e: 0, k: 0 };
        let (x, y) = if self.ask_dice(2) == 0 { (a, b) } else { (b, a) };
        self.ask(kind, c(x), c(y))
    }
    fn ask(&mut self, kind: usize, x: Cl, y: Cl) {
        self.en.ask.count[kind][0] += 1;
        let d = self.depth;
        // a yes is judged there
        let r = self.conv(x, y);
        self.depth = d;
        match r {
            Err(_) => self.en.ask.count[kind][3] += 1,
            Ok(true) => self.en.ask.count[kind][1] += 1,
            Ok(false) => {
                self.en.ask.count[kind][2] += 1;
                let (Ok(a), Ok(b)) = (self.ask_force(x), self.ask_force(y)) else { return };
                let d = std::mem::replace(
                    &mut self.depth,
                    (self.cl.chain.len() as u32).max(nd(a).cell.max(nd(b).cell) as u32),
                );
                match self.ask_plain(&[a, b], |k| k.def_eq(a, b)) {
                    None => self.en.ask.count[kind][4] += 1,
                    Some(true) => {
                        self.en.ask.count[kind][5] += 1;
                        self.en.ask.shown += 1;
                        if self.en.ask.shown <= 20 {
                            eprintln!(
                                "ask: {}: the engine says different, the plain rules equal:\n  {}\n  {}",
                                NAMES[kind],
                                self.show(a, 6),
                                self.show(b, 6)
                            );
                            self.ask_narrow(a, b, 60)
                        }
                    }
                    _ => {}
                }
                self.depth = d;
            }
        }
    }
    /// The engine says that a and b differ, the plain rules that they are equal: the smallest parts of which that is
    /// still so.
    fn ask_narrow(&mut self, a: u32, b: u32, fuel: u32) {
        let c = |n| Cl { n, e: 0, k: 0 };
        // no, and really equal?
        let wrong = |k: &mut Kernel, x: u32, y: u32| {
            x != y && matches!(k.conv(c(x), c(y)), Ok(false)) && k.ask_plain(&[x, y], |k| k.def_eq(x, y)) == Some(true)
        };
        let (r, q) = (*nd(a), *nd(b));
        let mut parts = vec![];
        if fuel > 0 {
            if r.tag == APP && q.tag == APP && nargs(a) == nargs(b) {
                let ((f, x), (g, y)) = (self.spine(a), self.spine(b));
                parts.push((f, g));
                parts.extend(x.into_iter().zip(y));
            }
            if r.tag == PROJ && q.tag == PROJ && r.b == q.b {
                parts.push((r.c, q.c))
            }
            if r.tag == q.tag && (r.tag == LAM || r.tag == PI) {
                parts.push((r.a, q.a));
                let v = self.open(r.a);
                parts.push((self.instantiate(r.b, v), self.instantiate(q.b, v)));
            }
            for &(x, y) in &parts {
                if wrong(self, x, y) {
                    return self.ask_narrow(x, y, fuel - 1);
                }
            }
            // no part: the weak head forms, one side at a time
            for (x, y, left) in [(a, b, true), (b, a, false)] {
                if let Some(w) = self.ask_plain(&[x], |k| k.whnf(x)) {
                    if w != x && wrong(self, w, y) {
                        return if left { self.ask_narrow(w, y, fuel - 1) } else { self.ask_narrow(y, w, fuel - 1) };
                    }
                }
            }
        }
        eprintln!("ask: narrowed to ({} steps left):\n  {}\n  {}", fuel, self.show(a, 9), self.show(b, 9));
        for (x, y) in parts {
            let p = self.ask_plain(&[x, y], |k| k.def_eq(x, y));
            let e = self.conv(c(x), c(y)).ok();
            eprintln!("ask:   part {} ==? {}: engine {e:?} plain {p:?}", self.show(x, 3), self.show(y, 3))
        }
        for x in [a, b] {
            let t = self.ask_type(x);
            eprintln!("ask:   type {}", t.map_or("?".into(), |t| self.show(t, 5)))
        }
    }
    /// The level parameters in n (a few).
    fn ask_params(&self, n: u32, out: &mut Vec<NameId>, fuel: &mut u32) {
        let r = nd(n);
        if r.flags & F_LP == 0 || *fuel == 0 {
            return;
        }
        *fuel -= 1;
        match r.tag {
            APP | LAM | PI => {
                self.ask_params(r.a, out, fuel);
                self.ask_params(r.b, out, fuel)
            }
            LET => {
                self.ask_params(r.a, out, fuel);
                self.ask_params(r.b, out, fuel);
                self.ask_params(r.c, out, fuel)
            }
            PROJ => self.ask_params(r.c, out, fuel),
            SORT => self.ask_level(r.a, out),
            CONST => {
                for &l in self.lv.list(r.b) {
                    self.ask_level(l, out)
                }
            }
            _ => {}
        }
    }
    fn ask_level(&self, l: LevelId, out: &mut Vec<NameId>) {
        match self.lv.get(l) {
            LNode::Zero => {}
            LNode::Succ(a) => self.ask_level(a, out),
            LNode::Max(a, b) | LNode::IMax(a, b) => {
                self.ask_level(a, out);
                self.ask_level(b, out)
            }
            LNode::Param(p) => {
                if !out.contains(&p) {
                    out.push(p)
                }
            }
        }
    }
    fn ask_levels(&mut self, a: u32) {
        // the types of variables do not change with the term: only terms without variables stay well typed
        if nd(a).cell != 0 {
            return;
        }
        let (mut ps, mut fuel) = (vec![], 200);
        self.ask_params(a, &mut ps, &mut fuel);
        if ps.is_empty() {
            return;
        }
        let mut ls: Vec<LevelId> = ps.iter().map(|&p| self.lv.mk(LNode::Param(p))).collect();
        let i = self.ask_dice(ps.len() as u32) as usize;
        ls[i] = match self.ask_dice(4) {
            0 => self.lv.mk(LNode::Zero),
            1 => self.lv.mk(LNode::Succ(ls[i])),
            2 => ls[(i + 1) % ls.len()],
            _ => {
                let o = self.lv.mk(LNode::Zero);
                self.lv.mk(LNode::Succ(o))
            }
        };
        let l = self.lv.mk_list(&ls);
        let up = self.lv.params_id(&ps);
        let s = self.lv.sub(up, l);
        let b = self.inst_levels(a, &ps, l);
        self.ask_nodes(2, a, b);
        let (e, _) = self.cl.new_env(0, s);
        self.ask(3, Cl { n: a, e, k: 0 }, Cl { n: a, e: 0, k: 0 });
        self.ask(6, Cl { n: a, e, k: 0 }, Cl { n: b, e: 0, k: 0 });
    }
    /// One node in environments that differ in one variable.
    fn ask_env(&mut self, x: Cl) {
        if x.k != 0 || x.n == 0 || nd(x.n).range == 0 || nd(x.n).range > 64 {
            return;
        }
        let r = nd(x.n);
        let len = r.range as u32;
        let l = r.mask.count_ones();
        let mut m = r.mask;
        for _ in 0..self.ask_dice(l) {
            m &= m - 1
        }
        let i = m.trailing_zeros();
        let [n, e] = entry(x.e, i);
        let Ok(v) = self.ask_force(Cl { n, e, k: 0 }) else { return };
        let (s, t) = (self.cl.stop, self.cl.etop);
        let (ls, sort) = (env(x.e).ls, self.mk_sort(0));
        for kind in [6, 4, 5] {
            // 6: a copy; 4, 5: another value for variable i; the number of the environment is the same each time
            self.cl.stop = s;
            self.cl.etop = t;
            let (e, off) = self.cl.new_env(len, ls);
            for j in 0..len {
                *slot(off + len - 1 - j) = if r.mask >> j & 1 != 0 { entry(x.e, j) } else { [sort, 0] }
            }
            if kind != 6 {
                let Some(w) = self.ask_other(v) else { return };
                // a variable of an earlier question could be one that the engine opens in this one (`audit_door`)
                if nd(w).cell as u32 > self.e_above() {
                    return;
                }
                *slot(off + len - 1 - i) = [w, 0];
                let Ok(z) = self.ask_force(Cl { n: x.n, e, k: 0 }) else { return };
                if !self.ask_typed(z) {
                    continue;
                }
            }
            self.ask(kind, Cl { n: x.n, e, k: 0 }, x);
        }
    }
    /// The type the front gives is the plain one.
    pub fn ask_type_of(&mut self, x: Cl, t: Cl) {
        self.ask_front("type_clo", x, t, |k, a| k.infer(a, false))
    }
    /// The level of the sort x lies in.
    pub fn ask_sort_of(&mut self, x: Cl, l: LevelId) {
        let s = self.mk_sort(l);
        self.ask_front("sort_clo", x, Cl { n: s, e: 0, k: 0 }, |k, a| {
            let t = k.infer(a, false)?;
            let l = k.ensure_sort(t)?;
            Ok(k.mk_sort(l))
        })
    }
    /// The weak head form the front gives is equal to the term, and it is one.
    pub fn ask_whnf_of(&mut self, x: Cl, w: Cl) {
        if self.en.judge || self.en.ask.on || self.audit_skip() {
            return;
        }
        self.ask_front("whnf_clo", x, w, |k, a| k.whnf(a));
        let (Ok(a), Ok(b)) = (self.ask_force(x), self.ask_force(w)) else { return };
        let d = std::mem::replace(&mut self.depth, (self.cl.chain.len() as u32).max(nd(a).cell.max(nd(b).cell) as u32));
        if let Some(p) = self.ask_plain(&[a], |k| k.whnf(a)) {
            if matches!(nd(p).tag, PI | SORT) && nd(p).tag != nd(b).tag {
                limit(&format!("AUDIT: whnf_clo stops too early:\n  {}\n  {}", self.show(a, 6), self.show(b, 6)))
            }
        }
        self.depth = d;
    }
    fn ask_front(&mut self, who: &str, x: Cl, y: Cl, f: impl FnOnce(&mut Kernel, u32) -> R<u32>) {
        if self.en.judge || self.en.ask.on || self.audit_skip() {
            return;
        }
        let lost = || {
            audit_count::count(0);
            audit_count::count(2)
        };
        let (Ok(a), Ok(b)) = (self.ask_force(x), self.ask_force(y)) else { return lost() };
        let d = std::mem::replace(&mut self.depth, (self.cl.chain.len() as u32).max(nd(a).cell.max(nd(b).cell) as u32));
        match self.ask_plain(&[a], |k| Ok(f(k, a))) {
            Some(Ok(t)) => self.audit_nodes(who, t, b),
            // the term is well typed: the plain rules have an answer
            Some(Err(Stop::Reject(m))) => {
                limit(&format!("AUDIT: {who}: the plain rules refuse the term: {m}\n  {}", self.show(a, 6)))
            }
            _ => lost(),
        }
        self.depth = d;
    }
}
