//! Interned names: the same name always has the same id, whatever number the file gave it (condition 30). A name is its
//! parent, a kind and a text; the text of a numeral is its decimal form without leading zeros, so equal texts are equal
//! numbers. All texts stand in one array.
use crate::heap::limit;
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
#[derive(Clone, Copy)]
struct Ent {
    parent: NameId,
    off: u32,
    len: u32, // NUM: the last component is a number
}
const NUM: u32 = 1 << 31;

pub struct Names {
    ents: Vec<Ent>,
    text: Vec<u8>,
    tab: Vec<u64>, // open addressing: hash << 32 | id; 0: free
}
impl Names {
    pub fn new() -> Names {
        Names {
            ents: vec![Ent { parent: 0, off: 0, len: 0 }],
            text: Vec::with_capacity(1 << 16),
            tab: vec![0; 1 << 12],
        }
    }
    pub fn len(&self) -> usize {
        self.ents.len()
    }
    /// An export of this size comes: room for its names, one in about a thousand bytes. (Pages nobody writes to cost
    /// nothing.)
    pub fn room(&mut self, bytes: usize) {
        let n = (bytes / 1000).min(NAMES_MAX);
        self.ents.reserve(n);
        self.text.reserve(n * 8);
        if self.tab.len() < n * 2 && !cfg!(tiny) {
            self.grow((n * 2).next_power_of_two())
        }
    }
    pub fn intern(&mut self, n: Name) -> NameId {
        match n {
            Name::Anon => 0,
            Name::Str(p, s) => self.str(p, &s),
            Name::Num(p, n) => self.num(p, &n.to_decimal()),
        }
    }
    pub fn str(&mut self, pre: NameId, s: &str) -> NameId {
        self.add(pre, 0, s.as_bytes())
    }
    /// `digits`: a natural in decimal, without leading zeros.
    pub fn num(&mut self, pre: NameId, digits: &str) -> NameId {
        self.add(pre, NUM, digits.as_bytes())
    }
    fn add(&mut self, pre: NameId, kind: u32, s: &[u8]) -> NameId {
        let mut b = Vec::with_capacity(s.len() + 32);
        b.extend_from_slice(s);
        b.resize(s.len() + 32, 0);
        unsafe { self.add_raw(pre, kind != 0, b.as_ptr(), s.len()) }
    }
    /// The name with this last component: `len` bytes at p, valid UTF-8, or the digits of a number. 32 bytes after them
    /// can be read.
    #[inline(always)]
    pub unsafe fn add_raw(&mut self, parent: NameId, num: bool, p: *const u8, len: usize) -> NameId {
        let mut h = (parent as u64) << 1 | num as u64;
        let mut i = 0;
        while i + 8 <= len {
            h = _mm_crc32_u64(h, (p.add(i) as *const u64).read_unaligned());
            i += 8;
        }
        h = _mm_crc32_u64(h, (p.add(i) as *const u64).read_unaligned() & !(!0 << (8 * (len & 7))));
        let mask = self.tab.len() - 1;
        let mut at = h as usize & mask;
        loop {
            let e = *self.tab.get_unchecked(at);
            if e == 0 {
                break;
            }
            if e >> 32 == h && self.is(e as u32, parent, num, std::slice::from_raw_parts(p, len)) {
                return e as u32;
            }
            at = (at + 1) & mask;
        }
        let id = self.ents.len() as u32;
        // every name has a record there, declared or not
        if id as usize >= NAMES_MAX {
            limit("too many names")
        }
        let off = self.text.len();
        if len >= NUM as usize || off + len >= u32::MAX as usize {
            limit("too much text in names")
        }
        if self.text.capacity() - off < len + 32 {
            self.text.reserve(len + 32)
        }
        let to = self.text.as_mut_ptr().add(off);
        let mut i = 0;
        loop {
            (to.add(i) as *mut [u8; 32]).write_unaligned((p.add(i) as *const [u8; 32]).read_unaligned());
            i += 32;
            if i >= len {
                break;
            }
        }
        self.text.set_len(off + len);
        self.ents.push(Ent { parent, off: off as u32, len: len as u32 | (num as u32) << 31 });
        *self.tab.get_unchecked_mut(at) = h << 32 | id as u64;
        if self.ents.len() * 2 > self.tab.len() {
            self.grow(self.tab.len() * 4)
        }
        id
    }
    #[cold]
    #[inline(never)]
    fn is(&self, id: NameId, parent: NameId, num: bool, s: &[u8]) -> bool {
        let e = self.ents[id as usize];
        e.parent == parent && e.len == s.len() as u32 | (num as u32) << 31 && self.text(id) == s
    }
    #[cold]
    #[inline(never)]
    fn grow(&mut self, slots: usize) {
        let mask = slots - 1;
        let old = std::mem::replace(&mut self.tab, vec![0; mask + 1]);
        for e in old {
            if e == 0 {
                continue;
            }
            let mut at = (e >> 32) as usize & mask;
            while self.tab[at] != 0 {
                at = (at + 1) & mask
            }
            self.tab[at] = e;
        }
    }
    /// The text of the last component.
    pub fn text(&self, n: NameId) -> &[u8] {
        let e = self.ents[n as usize];
        &self.text[e.off as usize..][..(e.len & !NUM) as usize]
    }
    pub fn parent(&self, n: NameId) -> NameId {
        self.ents[n as usize].parent
    }
    pub fn is_num(&self, n: NameId) -> bool {
        self.ents[n as usize].len & NUM != 0
    }
    /// `dotted("Nat.add")`: a name of string components.
    pub fn dotted(&mut self, s: &str) -> NameId {
        s.split('.').fold(0, |p, c| self.str(p, c))
    }
    /// For messages only.
    pub fn show(&self, n: NameId) -> String {
        if n == 0 {
            return String::new();
        }
        let s = String::from_utf8_lossy(self.text(n));
        match self.parent(n) {
            0 => s.into_owned(),
            p => format!("{}.{}", self.show(p), s),
        }
    }
}
