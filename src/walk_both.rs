//! The visit by machine code and by the plain version, in the audit build only.
//!
//! The audit build walks each term with the plain version and asks its judges on the way. When that is over the stamps are taken
//! back and the same term is walked twice more, without judges: by the plain version, and by the machine code of `walk_app.rs`
//! as the normal build runs it. The two must give the same answer after the same questions in the same order, and leave the
//! same stamps. A refused term is compared, too. What differs is an `AUDIT` line and exit 2.
//!
//! The first walk is no part of the comparison: it goes into what `pair_block` calls clean, to judge that.
//!
//! What it rests on. The machine code writes stamps, the context with its types, slots and environments, and two tables it
//! fills before each use (`CELLS`, the program of a domain at work). Whatever is kept longer is written by Rust's functions,
//! the same for both. Whoever lets the machine code write such a table has to give the plain walk one of its own, or it
//! believes what the machine code wrote. The two walks begin with the same tables, those the first walk left: so a question
//! that was asked before is answered at once in both. That it is asked is what the trace says.
use super::*;

/// The stamps written since the last `begin`: the node, and the stamp it had. Memory of its own, for the machine code
/// asks for no end: so many stamps no term writes in a day.
const OLD_AT: usize = 0x3e00_0000_0000;
const OLD_LEN: usize = 1 << 36;
#[no_mangle]
pub static mut LKE_V_NEXT: usize = 0;
/// 0: the walk that is judged; 1: the plain version, 2: the machine code, without judges
static mut MODE: u8 = 0;
/// A hash of all questions in their order, and their number.
static mut TRACE: [u64; 2] = [0; 2];
/// terms compared, accepted, refused, not compared (the first walk or the plain one came to a limit; the engine forgot its
/// nodes); questions, stamps; of those compared, made up by the judge
static mut COUNT: [u64; 7] = [0; 7];
/// How a term is walked: the node, and its type or 0.
pub(super) type Go = fn(&mut Kernel, u32, u32) -> W<u32>;

#[inline(always)]
pub fn quiet() -> bool {
    unsafe { MODE != 0 }
}
#[inline(always)]
pub(super) fn by_hand() -> bool {
    unsafe { MODE == 2 }
}
/// Checks of one spine that are done together. The machine code does all of them together, and so must the plain version
/// when the two are compared: with another number they come in another order.
#[inline(always)]
pub(super) fn run() -> usize {
    if quiet() {
        usize::MAX
    } else {
        RUN
    }
}
/// A stamp is written; `LKE_A_KEEP` in walk_app.rs does the same.
#[inline(always)]
pub(super) fn stamped(n: u32, old: u32) {
    unsafe {
        *(LKE_V_NEXT as *mut [u32; 2]) = [n, old];
        LKE_V_NEXT += 8
    }
}
#[inline(always)]
pub(crate) fn trace(words: &[u64]) {
    if quiet() {
        unsafe {
            for &x in words {
                TRACE[0] = (TRACE[0] ^ x).wrapping_mul(0x9E37_79B9_7F4A_7C15).rotate_left(29)
            }
            TRACE[1] += 1
        }
    }
}
/// A closure and what its environment holds.
#[inline(always)]
pub(super) fn trace_cl(x: Cl) {
    if quiet() {
        trace(&[two(x.n, x.e)]);
        // no node: then `e` is no environment
        if x.n == 0 {
            return;
        }
        let v = env(x.e);
        trace(&[v.len as u64, v.ls as u64]);
        if !is_ctx(x.e) && x.e != 0 {
            for i in 0..v.len {
                let [n, e] = *slot(v.off + i);
                trace(&[two(n, e)])
            }
        }
    }
}
pub(super) fn begin() {
    unsafe {
        if LKE_V_NEXT == 0 {
            crate::heap::map_fixed(OLD_AT, OLD_LEN)
        }
        LKE_V_NEXT = OLD_AT;
        COPIES = Some(crate::alike::state())
    }
}
/// What the questions about copies went by when the term's first walk began (`alike.rs`).
static mut COPIES: Option<crate::alike::State> = None;
/// The stamps of the walk that ended, node and stamp by node, and all taken back.
fn take_back() -> Vec<(u32, u32)> {
    let old = unsafe { std::slice::from_raw_parts(OLD_AT as *const [u32; 2], (LKE_V_NEXT - OLD_AT) / 8) };
    let mut new: Vec<_> = old.iter().map(|&[n, _]| (n, unsafe { *stamp(n) })).collect();
    for &[n, s] in old.iter().rev() {
        unsafe { *stamp(n) = s }
    }
    new.sort_unstable();
    new.dedup();
    new
}
extern "C" fn report() {
    let c = unsafe { COUNT };
    eprintln!("audit: visit: machine code and plain version agree on {} terms, {} of them made up, {} accepted, {} refused, with {} questions and {} stamps; {} terms not compared", c[0], c[6], c[1], c[2], c[4], c[5], c[3])
}
#[derive(PartialEq, Debug)]
struct Walked {
    /// the level of a type, or the refusal
    answer: Result<u32, String>,
    trace: [u64; 2],
    /// open variables at the end, more than none after a refusal; and what is left of `FREE_STEPS`
    open: usize,
    left: (i32, i32),
}
impl Kernel {
    /// The term n was walked by `go` with the answer `first`. `begin` was called before that. A limit ends the program here, also for
    /// a made-up term: nothing may unwind through the machine code. The first walk met none.
    pub(super) fn both(&mut self, n: u32, ty: u32, go: Go, first: R<u32>) -> R<u32> {
        if self.audit_skip() {
            return first;
        }
        let c = unsafe { &mut *std::ptr::addr_of_mut!(COUNT) };
        if c.iter().all(|&x| x == 0) {
            extern "C" {
                fn atexit(f: extern "C" fn()) -> i32;
            }
            unsafe { atexit(report) };
        }
        if matches!(first, Err(Stop::Decline(_))) {
            c[3] += 1;
            return first;
        }
        let after = take_back();
        let era = self.ex.era;
        let (before, copies) = (unsafe { (*std::ptr::addr_of_mut!(COPIES)).take().unwrap() }, crate::alike::state());
        crate::alike::put_back(&before);
        let (plain, a) = self.once_more(1, n, ty, go);
        crate::alike::put_back(&before);
        let (machine, b) = self.once_more(2, n, ty, go);
        crate::alike::put_back(&copies);
        for (n, s) in after {
            unsafe { *stamp(n) = s }
        }
        self.cl.chain.truncate(0);
        self.cl.begin();
        kept_anew();
        if matches!(&plain.answer, Err(m) if m.starts_with("limit")) || era != self.ex.era {
            c[3] += 1;
            return first;
        }
        if plain != machine || a != b || first.is_ok() != plain.answer.is_ok() {
            let i = (0..a.len().max(b.len())).find(|&i| a.get(i) != b.get(i));
            limit(&format!(
                "AUDIT: the visit by machine code and by the plain version: the term {n} for {ty}\n  first {}\n  plain {plain:?} {} stamps\n  machine {machine:?} {} stamps\n  first other stamp: {:?}\n  {}",
                first.is_ok(),
                a.len(),
                b.len(),
                i.map(|i| (a.get(i), b.get(i))),
                self.show(n, 6)
            ))
        }
        c[0] += 1;
        c[6] += walk_yes::inside() as u64;
        c[if first.is_ok() { 1 } else { 2 }] += 1;
        c[4] += plain.trace[1];
        c[5] += a.len() as u64;
        first
    }
    fn once_more(&mut self, mode: u8, n: u32, ty: u32, go: Go) -> (Walked, Vec<(u32, u32)>) {
        self.cl.chain.truncate(0);
        self.cl.begin();
        kept_anew();
        begin();
        unsafe { (TRACE, MODE) = ([7, 0], mode) }
        let r = go(self, n, ty);
        unsafe { MODE = 0 }
        let answer = r.map_err(|e| match *e {
            Stop::Reject(m) => m,
            Stop::Decline(m) => format!("limit: {m}"),
        });
        let w = unsafe { Walked { answer, trace: TRACE, open: self.cl.chain.len(), left: (LEVELS_LEFT, FAR_LEFT) } };
        (w, take_back())
    }
}
