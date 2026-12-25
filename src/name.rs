//! Interned names: the same name always has the same id, whatever number the file gave it (condition 30). A name is its
//! parent, a kind and a text; the text of a numeral is its decimal form without leading zeros, so equal texts are equal
//! numbers.
use crate::heap::{clear, limit, PAGE};
use crate::info::NAMES_MAX;
use crate::kernel::*;
use std::arch::x86_64::_mm_crc32_u64;

/// For the tables of the reader whose keys are texts or lists of numbers: eight bytes a step.
#[derive(Default, Clone, Copy)]
pub struct TextHasher(u64);
impl std::hash::Hasher for TextHasher {
    fn finish(&self) -> u64 {
        self.0.wrapping_mul(0x9E37_79B9_7F4A_7C15) // the table wants the upper bits, too
    }
    #[inline]
    fn write(&mut self, b: &[u8]) {
        let c = b.chunks_exact(8);
        let mut last = [0; 8];
        last[..c.remainder().len()].copy_from_slice(c.remainder());
        for x in c {
            self.write_u64(u64::from_le_bytes(x.try_into().unwrap()))
        }
        self.write_u64(u64::from_le_bytes(last) ^ (b.len() as u64) << 56)
    }
    #[inline]
    fn write_u64(&mut self, x: u64) {
        self.0 = unsafe { _mm_crc32_u64(self.0, x) }
    }
    fn write_u32(&mut self, x: u32) {
        self.write_u64(x as u64)
    }
    fn write_usize(&mut self, x: usize) {
        self.write_u64(x as u64)
    }
}
pub type TextMap<K, V> = std::collections::HashMap<K, V, std::hash::BuildHasherDefault<TextHasher>>;

/// For whoever makes a name by hand.
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub enum Name {
    Anon,
    Str(NameId, Box<str>),
    Num(NameId, crate::nat::Nat), // the number is a natural of any size
}
/// The tables of names stand at fixed places, so that the reader's loop, which adds most names itself, reaches them all
/// from one base: the table in front of it, behind it the records and then the names by their number in the file. The
/// texts begin at a multiple of 2^32: the low half of the place where a text stands is its offset.
pub const NAMES_AT: usize = 0x3500_0000_0000;
/// By slot: hash << 32 | id, open addressing, at most half full; 0: free.
pub const TAB_AT: usize = NAMES_AT - PAGE - TAB_BYTES;
/// At its largest: twice as many slots as names, and the names are at most `NAMES_MAX`.
pub const TAB_BYTES: usize = 1 << 30;
/// By id: two words, the parent, with `NUM` when the last component is a number, and where the text begins. It ends
/// where the next name's begins.
const ENTS: *mut [u32; 2] = NAMES_AT as *mut [u32; 2];
pub const LIST_AT: usize = NAMES_AT + (1 << 30);
pub const TEXT_AT: usize = NAMES_AT + (1 << 32);
pub const NUM: u32 = 1 << 31;
/// Slots at the start.
const SLOTS: usize = if cfg!(tiny) { 1 << 5 } else { 1 << 12 };
/// The tiny build keeps so few bits of a hash that different names share one.
pub const HASH: u32 = if cfg!(tiny) { 0x3F } else { u32::MAX };
const _: () = assert!(NAMES_MAX * 8 + PAGE <= 1 << 30 && FILE_NAMES * 4 <= 1 << 30);

/// What changes when a name comes. One thread reads and checks.
#[repr(C)]
pub struct State {
    pub mask: u64, // slots less one
    pub at: u64,   // where the next text goes
    pub n: u64,    // the next name's id
}
pub struct Shared(pub std::cell::UnsafeCell<State>);
unsafe impl Sync for Shared {}
pub static STATE: Shared = Shared(std::cell::UnsafeCell::new(State { mask: SLOTS as u64 - 1, at: TEXT_AT as u64, n: 1 }));
/// Everybody reads and writes the fields through this pointer: a reference to the whole would have to be the only one,
/// and `slots`, `text` and `len` look at the state while others are in the middle of a change.
fn state() -> *mut State {
    STATE.0.get()
}

/// The names of the file by their number there; 0 is the anonymous one.
pub struct FileNames {
    n: usize,
}
/// So many lines with names at most: their numbers are used times 4 in 32 bits. (Equal names have one id, so `Names`
/// counts fewer.)
pub const FILE_NAMES: usize = 1 << 28;
impl FileNames {
    /// Only the anonymous name: `Names::new` was here.
    pub fn new() -> FileNames {
        FileNames { n: 1 }
    }
    /// The first n, for one who reads the file once more.
    pub fn first(n: usize) -> FileNames {
        FileNames { n }
    }
    #[inline(always)]
    pub fn len(&self) -> usize {
        self.n
    }
    #[inline(always)]
    pub fn get(&self, i: usize) -> Option<&NameId> {
        (i < self.n).then(|| unsafe { &*(LIST_AT as *const NameId).add(i) })
    }
    pub fn push(&mut self, id: NameId) {
        if self.n >= FILE_NAMES {
            limit("too many lines with names")
        }
        unsafe { *(LIST_AT as *mut NameId).add(self.n) = id }
        self.n += 1
    }
    pub fn truncate(&mut self, n: usize) {
        self.n = self.n.min(n)
    }
    /// The reader's loop has written the names up to this number.
    #[inline(always)]
    pub fn written(&mut self, n: usize) {
        self.n = n
    }
}

pub struct Names(());
impl Names {
    pub fn new() -> Names {
        Names(())
    }
    pub fn len(&self) -> usize {
        unsafe { (*state()).n as usize }
    }
    /// An export of this size comes: slots for its names, one in about a thousand bytes.
    pub fn room(&mut self, bytes: usize) {
        if !cfg!(tiny) {
            self.slots((bytes / 1000).min(NAMES_MAX))
        }
    }
    /// The table is at most half full with so many names.
    fn slots(&mut self, names: usize) {
        if names * 2 > unsafe { (*state()).mask } as usize + 1 {
            self.grow((names * 2).next_power_of_two())
        }
    }
    /// The reader's loop may add so many names, with so many bytes of text, and need not look at any limit. False: a
    /// limit is near.
    pub fn ready(&mut self, names: usize, bytes: usize) -> bool {
        let n = self.len() + names;
        if n >= NAMES_MAX || unsafe { (*state()).at } as usize + bytes >= TEXT_AT + u32::MAX as usize {
            return false;
        }
        self.slots(n);
        true
    }
    /// The same for the names of so many bytes of the file, and nothing done.
    #[inline(always)]
    pub fn clear(&self, bytes: usize) -> bool {
        let s = unsafe { &*state() };
        let (half, n) = ((s.mask as usize + 1) / 2, s.n as usize);
        half >= n && (half - n) * crate::read_fast::SHORT_NAME >= bytes && s.at as usize + bytes < TEXT_AT + u32::MAX as usize
    }
    pub fn intern(&mut self, n: Name) -> NameId {
        match n {
            Name::Anon => 0,
            Name::Str(p, s) => self.str(p, &s),
            Name::Num(p, n) => self.num(p, &n.to_decimal()),
        }
    }
    pub fn str(&mut self, pre: NameId, s: &str) -> NameId {
        self.add(pre, false, s.as_bytes())
    }
    /// `digits`: a natural in decimal, without leading zeros.
    pub fn num(&mut self, pre: NameId, digits: &str) -> NameId {
        self.add(pre, true, digits.as_bytes())
    }
    fn add(&mut self, pre: NameId, num: bool, s: &[u8]) -> NameId {
        let mut b = Vec::with_capacity(s.len() + 32);
        b.extend_from_slice(s);
        b.resize(s.len() + 32, 0);
        unsafe { self.add_raw(pre, num, b.as_ptr(), s.len()) }
    }
    /// The name with this last component: `len` bytes at p, valid UTF-8, or the digits of a number. 32 bytes after them
    /// can be read. The loop of `read_fast` does the same.
    pub unsafe fn add_raw(&mut self, parent: NameId, num: bool, p: *const u8, len: usize) -> NameId {
        let kin = parent | if num { NUM } else { 0 };
        let mut h = kin as u64;
        let mut i = 0;
        while i + 8 <= len {
            h = _mm_crc32_u64(h, (p.add(i) as *const u64).read_unaligned());
            i += 8;
        }
        h = _mm_crc32_u64(h, (p.add(i) as *const u64).read_unaligned() & !(!0 << (8 * (len & 7)))) & HASH as u64;
        let s = state();
        let tab = TAB_AT as *mut u64;
        let mut at = h & (*s).mask;
        loop {
            let e = *tab.add(at as usize);
            if e == 0 {
                break;
            }
            if e >> 32 == h && self.is(e as u32, kin, std::slice::from_raw_parts(p, len)) {
                return e as u32;
            }
            at = (at + 1) & (*s).mask;
        }
        let id = (*s).n as u32;
        // every name has a record there, declared or not
        if id as usize >= NAMES_MAX {
            limit("too many names")
        }
        let off = (*s).at as usize - TEXT_AT;
        if len >= u32::MAX as usize || off + len >= u32::MAX as usize {
            limit("too much text in names")
        }
        // up to 31 bytes behind the text's end: the table has room for them behind the last text (`tables.rs`)
        let mut i = 0;
        loop {
            (((*s).at as *mut u8).add(i) as *mut [u8; 32]).write_unaligned((p.add(i) as *const [u8; 32]).read_unaligned());
            i += 32;
            if i >= len {
                break;
            }
        }
        *ENTS.add(id as usize) = [kin, off as u32];
        *tab.add(at as usize) = h << 32 | id as u64;
        (*s).at += len as u64;
        (*s).n += 1;
        self.slots((*s).n as usize);
        id
    }
    /// The name with this last component, a string, if somebody has made it: the search of `add_raw`.
    pub fn find(&self, parent: NameId, s: &str) -> Option<NameId> {
        let s = s.as_bytes();
        let (words, mut last) = (s.chunks_exact(8), [0; 8]);
        last[..words.remainder().len()].copy_from_slice(words.remainder());
        let words = words.map(|w| u64::from_le_bytes(w.try_into().unwrap())).chain([u64::from_le_bytes(last)]);
        let h = words.fold(parent as u64, |h, w| unsafe { _mm_crc32_u64(h, w) }) & HASH as u64;
        let mask = unsafe { (*state()).mask };
        let mut at = h & mask;
        loop {
            let e = unsafe { *(TAB_AT as *const u64).add(at as usize) };
            if e == 0 {
                return None;
            }
            if e >> 32 == h && self.is(e as u32, parent, s) {
                return Some(e as u32);
            }
            at = (at + 1) & mask
        }
    }
    /// A new name that nobody can write: it has a number like any other name, but the table does not know it, so no text
    /// leads there, and the number is not given again.
    pub fn unwritten(&mut self) -> NameId {
        let s = state();
        let id = self.len() as u32;
        if id as usize >= NAMES_MAX {
            limit("too many names")
        }
        // a name without a parent and without a text
        unsafe {
            *ENTS.add(id as usize) = [0, ((*s).at as usize - TEXT_AT) as u32];
            (*s).n += 1
        }
        self.slots(self.len());
        id
    }
    #[cold]
    #[inline(never)]
    fn is(&self, id: NameId, kin: u32, s: &[u8]) -> bool {
        unsafe { (*ENTS.add(id as usize))[0] == kin && self.text(id) == s }
    }
    #[cold]
    #[inline(never)]
    fn grow(&mut self, slots: usize) {
        unsafe {
            let (s, tab) = (state(), TAB_AT as *mut u64);
            let old = std::slice::from_raw_parts(tab, (*s).mask as usize + 1);
            // one after the other: as a whole the C library would copy them, with one instruction (`clear`)
            let mut entries = Vec::with_capacity(self.len());
            entries.extend(old.iter().copied().filter(|&e| e != 0));
            clear(TAB_AT, old.len() * 8);
            let mask = slots - 1;
            for e in entries {
                let mut at = (e >> 32) as usize & mask;
                while *tab.add(at) != 0 {
                    at = (at + 1) & mask
                }
                *tab.add(at) = e;
            }
            (*s).mask = mask as u64
        }
    }
    /// The text of the last component.
    pub fn text(&self, n: NameId) -> &[u8] {
        assert!((n as usize) < self.len());
        unsafe {
            let from = (*ENTS.add(n as usize))[1] as usize;
            let to = if n as usize + 1 < self.len() {
                (*ENTS.add(n as usize + 1))[1] as usize
            } else {
                (*state()).at as usize - TEXT_AT
            };
            std::slice::from_raw_parts((TEXT_AT + from) as *const u8, to - from)
        }
    }
    fn kin(&self, n: NameId) -> u32 {
        assert!((n as usize) < self.len());
        unsafe { (*ENTS.add(n as usize))[0] }
    }
    pub fn parent(&self, n: NameId) -> NameId {
        self.kin(n) & !NUM
    }
    pub fn is_num(&self, n: NameId) -> bool {
        self.kin(n) & NUM != 0
    }
    /// `dotted("Nat.add")`: a name of string components.
    pub fn dotted(&mut self, s: &str) -> NameId {
        s.split('.').fold(0, |p, c| self.str(p, c))
    }
    /// For messages only.
    pub fn show(&self, n: NameId) -> String {
        let (mut parts, mut p) = (Vec::new(), n);
        while p != 0 {
            parts.push(String::from_utf8_lossy(self.text(p)));
            p = self.parent(p)
        }
        parts.reverse();
        parts.join(".")
    }
}
