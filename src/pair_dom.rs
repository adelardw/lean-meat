//! The domains of the context's variables, each with its own variables numbered in the order they are met.
//!
//! The same domain stands at many depths of the context, each time as another node. Programs are compiled for its
//! *shape*: the term with variable numbers replaced by slots 0, 1, .. in the order of a walk. What a domain adds to its
//! shape is the list of its variables by slot (`vars`).
//!
//! **The text of a domain** says what its shape is; equal texts are found by a hash and compared word by word. It is
//! written with a stack of terms that wait, the last one first; a term below d binders of the domain is
//! - its id (the lowest two bits are 0), if nothing loose in it but those d binders;
//! - `VAR` | slot << 2, if it is a variable;
//! - otherwise `KIND` | tag << 2 | number of arguments << 10, then its parts, each as an id, a `VAR`, or `LATER`, and
//!   then it waits.
//!
//! *Two domains with the same text are the same term but for the numbers of their loose variables, slot by slot*: read
//! both texts at once. The stacks are equal in length and depths at the start; equal words say the same kind of term
//! with the same number of parts, so the same is put on both stacks; an id is the same node, whose loose variables all
//! belong to the d binders. A projection's name and field stand behind its tag as they are.
use super::code::{Al, BVS, TINY};
use crate::heap::*;
use crate::kernel::*;
use std::arch::x86_64::_mm_crc32_u64;
use std::ptr::addr_of_mut;

const VAR: u32 = 1;
const KIND: u32 = 2;
const LATER: u32 = 3;
const _: () = assert!(NU == 4);
/// The second word of a key (`pair_compile`): the lowest two bits say what the others are. 0: the argument's td. LEVEL:
/// the argument is a sort, its type `Sort` of the level above the bits. LITERAL: its type, this node. CONTEXT: a
/// variable of the context, its domain; with bit 31 (a node of the file has none) the number of the domain's shape.
pub const LEVEL: u32 = 1;
pub const LITERAL: u32 = 2;
pub const CONTEXT: u32 = 3;
pub const SHAPE: u32 = CONTEXT | 1 << 31;
/// Longest text of a shape, highest variable in it, its variables, terms that wait. Beyond: no program.
const WORDS: usize = if TINY { 60 } else { 1500 };
pub const VMAX: usize = if TINY { 8 } else { 4096 };
/// A variable's number has an entry in `BV` of its own: the context is no deeper than this leaves room for.
const _: () = assert!(BVS > crate::clo::DEPTH + 4096);
const NV: usize = 64;
const WAIT: usize = 128;

#[derive(Clone, Copy)]
pub struct Shape {
    pub rep: u32,  // the first domain of this shape
    pub vars: u32, // its variables: first index into `Doms::vars`
    pub nv: u32,
    off: u32,
    len: u32,
}
/// Nothing here is ever taken back in a run: an index stays what it is (but `cut`, in the audit build, when no program
/// is left that knows it).
pub struct Doms {
    /// second word of the key (0: no program for this domain), first variable in `vars`, the domain
    pub doms: Vec<[u32; 3]>,
    pub vars: Vec<u32>,
    pub shapes: Vec<Shape>,
    words: Vec<u32>,
    /// hash tables, powers of two, at most half full: (hash of the text, 1 + shape); (domain, index into `doms`)
    tab: Vec<(u32, u32)>,
    of: Vec<(u32, u32)>,
    nof: usize,
}
static mut DOMS: Option<Doms> = None;
/// By cell of the context what `pair_var` wants to know of it: the second word of the key, and above it where the
/// domain's variables begin in `Doms::vars`. 0: not asked yet; a low half of 0: no program for this domain.
pub const CTX: *mut u64 = 0x3100_0000_0000 as *mut u64;
pub fn map_ctx() {
    map_fixed(CTX as usize, crate::clo::CELLS_MAX * 8);
}
/// The text that is being written, its variables, by variable 1 + its slot (all 0 between two texts), what waits.
struct Pen {
    text: [u32; WORDS + 264],
    vs: [u32; NV],
    slot: [u8; VMAX],
    wait: [(u32, u32); WAIT + 260],
}
static mut PEN: Al<Pen> = Al(Pen { text: [0; WORDS + 264], vs: [0; NV], slot: [0; VMAX], wait: [(0, 0); WAIT + 260] });

#[inline(always)]
pub fn doms() -> &'static mut Doms {
    unsafe {
        let s = &mut *addr_of_mut!(DOMS);
        if s.is_none() {
            start(s)
        }
        s.as_mut().unwrap_unchecked()
    }
}
/// The variables of the domain with the word w in `CTX`: there is a word only when `doms` has been called.
#[inline(always)]
pub unsafe fn vars_of(w: u64) -> *const u32 {
    let s = &*std::ptr::addr_of!(DOMS);
    #[cfg(any(audit, tiny))]
    if s.is_none() {
        limit("AUDIT: pair: a cell has its word, and there are no domains")
    }
    s.as_ref().unwrap_unchecked().vars.as_ptr().add((w >> 32) as usize)
}
#[cold]
#[inline(never)]
fn start(s: &mut Option<Doms>) {
    let n = if TINY { 2 } else { 1 << 12 };
    *s = Some(Doms {
        doms: vec![[0; 3]],
        vars: vec![],
        shapes: vec![],
        words: vec![],
        tab: vec![(0, 0); n],
        of: vec![(0, 0); n],
        nof: 0,
    });
}
#[inline(always)]
fn hash_id(b: u32) -> usize {
    unsafe { _mm_crc32_u64(0, b as u64) as usize }
}
fn hash_text(t: &[u32]) -> u32 {
    let mut h = t.len() as u64;
    for w in t.chunks_exact(2) {
        h = unsafe { _mm_crc32_u64(h, w[0] as u64 | (w[1] as u64) << 32) }
    }
    if t.len() & 1 != 0 {
        h = unsafe { _mm_crc32_u64(h, t[t.len() - 1] as u64) }
    }
    // the tiny build sees different texts with the same hash all the time
    if TINY {
        h as u32 & 3
    } else {
        h as u32
    }
}

impl Kernel {
    /// Index into `doms` for a cell of the context.
    #[inline(never)]
    pub(super) fn pair_dom(&mut self, cell: u32) -> u32 {
        let s = doms();
        let b = self.cl.cells[cell as usize].dom;
        if !is_file(b) {
            return 0;
        }
        let mask = s.of.len() - 1;
        let mut at = hash_id(b) & mask;
        loop {
            let (k, i) = s.of[at];
            if k == b {
                return i;
            }
            if k == 0 {
                return s.first(b, at);
            }
            at = (at + 1) & mask;
        }
    }
    /// The word of a cell in `CTX`, made when it is first asked for.
    #[cold]
    #[inline(never)]
    pub(super) fn ctx_word(&mut self, cell: u32) -> u64 {
        let i = self.pair_dom(cell);
        let [b, vs, _] = doms().doms[i as usize];
        let w = if b == 0 { 1 << 32 } else { (vs as u64) << 32 | b as u64 };
        unsafe { *CTX.add(cell as usize) = w }
        w
    }
}
impl Doms {
    /// b is asked for the first time; its place in the table is `at`.
    #[inline(never)]
    fn first(&mut self, b: u32, at: usize) -> u32 {
        let i = self.add_dom(b);
        self.of[at] = (b, i);
        self.nof += 1;
        if self.nof * 2 > self.of.len() {
            let n = self.of.len() * 4;
            let old = std::mem::replace(&mut self.of, vec![(0, 0); n]);
            for e in old {
                if e.0 == 0 {
                    continue;
                }
                let mut at = hash_id(e.0) & (n - 1);
                while self.of[at].0 != 0 {
                    at = (at + 1) & (n - 1)
                }
                self.of[at] = e;
            }
        }
        i
    }
    pub(super) fn add_dom(&mut self, b: u32) -> u32 {
        // both numbers are kept in 32 bits: cut off they would be those of another domain
        if (self.doms.len() | self.vars.len()) >> 32 != 0 {
            limit("pair: too many domains")
        }
        // bit 31 tells a shape from a node of the file; `pair_dom` asks for these only
        let d = if nd(b).range != 0 {
            self.shape(b)
        } else if is_file(b) {
            [b | CONTEXT, 0]
        } else {
            [0, 0]
        };
        self.doms.push([d[0], d[1], b]);
        self.doms.len() as u32 - 1
    }
    fn shape(&mut self, b: u32) -> [u32; 2] {
        let p = unsafe { &mut (*addr_of_mut!(PEN)).0 };
        let (n, nv) = write(p, b);
        for &v in &p.vs[..nv] {
            p.slot[v as usize] = 0
        }
        if n == 0 {
            return [0, 0];
        }
        let text = &p.text[..n];
        let h = hash_text(text);
        let v0 = self.vars.len();
        self.vars.extend_from_slice(&p.vs[..nv]);
        if self.shapes.len() * 2 >= self.tab.len() {
            self.grow()
        }
        let mask = self.tab.len() - 1;
        let mut i = h as usize & mask;
        loop {
            let (g, t) = self.tab[i];
            if t == 0 {
                break;
            }
            if g == h {
                let s = &self.shapes[t as usize - 1];
                if s.len as usize == n && self.words[s.off as usize..][..n] == *text {
                    return [SHAPE | (t - 1) << 2, v0 as u32];
                }
            }
            i = (i + 1) & mask;
        }
        let id = self.shapes.len() as u32;
        if id >> 29 != 0 || (self.words.len() | self.vars.len()) >> 32 != 0 {
            return [0, 0];
        }
        self.shapes.push(Shape { rep: b, vars: v0 as u32, nv: nv as u32, off: self.words.len() as u32, len: n as u32 });
        self.words.extend_from_slice(text);
        self.tab[i] = (h, id + 1);
        [SHAPE | id << 2, v0 as u32]
    }
    fn grow(&mut self) {
        let n = self.tab.len() * 4;
        self.tab = vec![(0, 0); n];
        for (k, s) in self.shapes.iter().enumerate() {
            let h = hash_text(&self.words[s.off as usize..][..s.len as usize]);
            let mut i = h as usize & (n - 1);
            while self.tab[i].1 != 0 {
                i = (i + 1) & (n - 1)
            }
            self.tab[i] = (h, k as u32 + 1);
        }
    }
    /// How much there is of everything `add_dom` makes; `cut` goes back to that.
    #[cfg(audit)]
    pub(super) fn sizes(&self) -> [usize; 4] {
        [self.shapes.len(), self.words.len(), self.vars.len(), self.doms.len()]
    }
    #[cfg(audit)]
    pub(super) fn cut(&mut self, z: [usize; 4]) {
        self.shapes.truncate(z[0]);
        self.words.truncate(z[1]);
        self.vars.truncate(z[2]);
        self.doms.truncate(z[3]);
        self.grow();
    }
}
/// The text of b in `p.text`: its length, 0 if it has none, and the number of variables in `p.vs`.
fn write(p: &mut Pen, b: u32) -> (usize, usize) {
    let (mut n, mut nv, mut sp) = (0usize, 0usize, 1usize);
    p.wait[0] = (b, 0);
    // a part of a term that stands below d binders
    macro_rules! part {
        ($e:expr, $d:expr) => {{
            let (e, d) = ($e, $d);
            let r = nd(e);
            p.text[n] = if r.range as u32 <= d { e }
            else if r.tag == BVAR {
                let v = (r.a - d) as usize;
                if v >= VMAX { return (0, nv) }
                if p.slot[v] == 0 {
                    if nv == NV { return (0, nv) }
                    p.vs[nv] = v as u32;
                    nv += 1;
                    p.slot[v] = nv as u8;
                }
                VAR | (p.slot[v] as u32 - 1) << 2
            } else {
                p.wait[sp] = (e, d);
                sp += 1;
                LATER
            };
            n += 1;
        }};
    }
    // b itself may be a variable
    if nd(b).tag == BVAR {
        part!(b, 0);
        return (n, nv);
    }
    while sp > 0 {
        // one term more takes at most 256 words and 255 places
        if n > WORDS || sp > WAIT {
            return (0, nv);
        }
        sp -= 1;
        let (e, d) = p.wait[sp];
        let r = nd(e);
        if r.range == RANGE_MAX || r.nargs == crate::heap::NARGS_MAX {
            return (0, nv);
        }
        p.text[n] = KIND | (r.tag as u32) << 2 | (r.nargs as u32) << 10;
        n += 1;
        match r.tag {
            APP => {
                let mut m = r;
                let mut f = e;
                for _ in 0..r.nargs {
                    part!(m.b, d);
                    f = m.a;
                    m = nd(f)
                }
                part!(f, d);
            }
            PI | LAM => {
                part!(r.a, d);
                part!(r.b, d + 1)
            }
            LET => {
                part!(r.a, d);
                part!(r.b, d);
                part!(r.c, d + 1)
            }
            PROJ => {
                p.text[n] = r.a;
                p.text[n + 1] = r.b;
                n += 2;
                part!(r.c, d)
            }
            _ => return (0, nv),
        }
    }
    (n, nv)
}
