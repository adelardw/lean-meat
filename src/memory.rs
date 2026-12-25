//! Memory for small things: free lists by size, one set a thread, nothing given back before the program ends.
//!
//! The C library's `malloc` and `free` cost about 180 instructions a pair here (measured on a large export); these cost
//! about 20. It knows nothing of terms or rules. What it promises is what `GlobalAlloc` asks: a block of the size and
//! alignment wanted that nobody else holds. The class of a block follows from its `Layout` alone, which the caller
//! gives again when he frees it, so nothing is written beside it.
use std::alloc::{GlobalAlloc, Layout, System};
use std::cell::UnsafeCell;
use std::mem::MaybeUninit;

/// Classes 1..=64: multiples of 16 bytes up to 1,024; behind them the powers of two up to `SMALL`. What is larger goes
/// to the C library.
const STEPS: usize = 1024;
const SMALL: usize = 1 << 16;
const CLASSES: usize = STEPS / 16 + 1 + 6;
/// Taken from the C library at once.
const CHUNK: usize = 1 << 20;

struct Lists {
    /// the first free block of each class; its first word is the next one
    free: [*mut u8; CLASSES],
    at: *mut u8,
    left: usize,
}
thread_local! {
    // constant and without a destructor: reading it never allocates, and it is there until the thread is gone. A block
    // that another thread frees goes to that thread's list, which is as good.
    static LISTS: UnsafeCell<Lists> = const { UnsafeCell::new(Lists { free: [std::ptr::null_mut(); CLASSES], at: std::ptr::null_mut(), left: 0 }) };
}

/// The class of a size and the bytes a block of it has. `size` is at most `SMALL`.
#[inline(always)]
fn class(size: usize) -> (usize, usize) {
    if size <= STEPS {
        let c = (size + 15) / 16;
        (c, c * 16)
    } else {
        let b = usize::BITS - (size - 1).leading_zeros(); // 2^b is the first power of two that holds it: 11 to 16
        (STEPS / 16 + b as usize - 10, 1 << b)
    }
}
#[inline(always)]
fn small(l: &Layout) -> bool {
    l.size() <= SMALL && l.align() <= 16
}
#[inline(always)]
unsafe fn take(size: usize) -> *mut u8 {
    let (c, bytes) = class(size);
    LISTS.with(|l| {
        let l = &mut *l.get();
        let p = l.free[c];
        if !p.is_null() {
            l.free[c] = *(p as *const *mut u8);
            #[cfg(any(audit, test))]
            filled(p, bytes);
            return p;
        }
        if l.left < bytes {
            return more(l, bytes);
        }
        let p = l.at;
        l.at = p.add(bytes);
        l.left -= bytes;
        p
    })
}
/// The system gives nothing: exit 2 on the spot. The standard library would end the program by a signal.
#[inline(always)]
fn given(p: *mut u8) -> *mut u8 {
    if p.is_null() {
        none()
    }
    p
}
#[cold]
#[inline(never)]
fn none() -> ! {
    stop(b"decline: out of memory\n")
}
/// Without new memory: `write` and `_exit` of the C library, which the program is linked with anyway.
#[cold]
#[inline(never)]
fn stop(text: &[u8]) -> ! {
    extern "C" {
        fn write(to: i32, text: *const u8, n: usize) -> isize;
        fn _exit(code: i32) -> !;
    }
    unsafe {
        write(2, text.as_ptr(), text.len());
        _exit(2)
    }
}
/// A new chunk; what was left of the old one is lost.
#[cold]
#[inline(never)]
unsafe fn more(l: &mut Lists, bytes: usize) -> *mut u8 {
    let p = given(System.alloc(Layout::from_size_align_unchecked(CHUNK, 16)));
    l.at = p.add(bytes);
    l.left = CHUNK - bytes;
    p
}
/// The test builds fill a block that is given back, and look when it is taken again: whoever wrote into it meanwhile
/// held it too long. What is taken is filled with something else, so that whoever reads before he writes does not find
/// what was there.
#[cfg(any(audit, test))]
const FREED: u8 = 0xA5;
#[cfg(any(audit, test))]
unsafe fn filled(p: *mut u8, bytes: usize) {
    if (8..bytes).any(|i| *p.add(i) != FREED) {
        stop(b"AUDIT: a block of memory was written to after it was given back\n")
    }
    std::ptr::write_bytes(p, 0x5B, bytes);
}
#[inline(always)]
unsafe fn put(p: *mut u8, size: usize) {
    let (c, _bytes) = class(size);
    LISTS.with(|l| {
        let l = &mut *l.get();
        #[cfg(any(audit, test))]
        std::ptr::write_bytes(p, FREED, _bytes);
        *(p as *mut *mut u8) = l.free[c];
        l.free[c] = p;
    })
}
/// `n` bytes in steps of 16; both blocks are of classes that hold the last step whole. What lies behind the n bytes was
/// perhaps never written, so the steps are not numbers.
#[inline(always)]
unsafe fn copy(from: *const u8, to: *mut u8, n: usize) {
    let mut i = 0;
    while i < n {
        *(to.add(i) as *mut MaybeUninit<u128>) = *(from.add(i) as *const MaybeUninit<u128>);
        i += 16;
    }
}

pub struct Memory;
unsafe impl GlobalAlloc for Memory {
    // calls, not copies: whoever allocates in a hot function does it on a rare way, and a hot function should not grow
    // by it
    #[inline(never)]
    unsafe fn alloc(&self, l: Layout) -> *mut u8 {
        if small(&l) {
            take(l.size())
        } else {
            given(System.alloc(l))
        }
    }
    #[inline(never)]
    unsafe fn dealloc(&self, p: *mut u8, l: Layout) {
        if small(&l) {
            put(p, l.size())
        } else {
            System.dealloc(p, l)
        }
    }
    #[inline(never)]
    unsafe fn alloc_zeroed(&self, l: Layout) -> *mut u8 {
        if !small(&l) {
            return given(System.alloc_zeroed(l));
        }
        let p = take(l.size());
        // the compiler makes one `memset` of such a loop, which is right for a short one only (`heap::clear`)
        if l.size() >= 2048 {
            crate::heap::clear(p as usize, l.size().next_multiple_of(16));
            return p;
        }
        let mut i = 0;
        while i < l.size() {
            *(p.add(i) as *mut u128) = 0;
            i += 16
        }
        p
    }
    #[inline(never)]
    unsafe fn realloc(&self, p: *mut u8, l: Layout, size: usize) -> *mut u8 {
        let new = Layout::from_size_align_unchecked(size, l.align());
        match (small(&l), small(&new)) {
            (false, false) => return given(System.realloc(p, l, size)),
            (true, true) if class(l.size()).0 == class(size).0 => return p,
            _ => {}
        }
        let q = self.alloc(new);
        let n = l.size().min(size);
        // a block of the C library need not have the last step whole
        if small(&l) && small(&new) {
            copy(p, q, n)
        } else {
            std::ptr::copy_nonoverlapping(p, q, n)
        }
        self.dealloc(p, l);
        q
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    /// Blocks of all sizes, taken, grown, shrunk and freed in a mixed order: each keeps what was written, is aligned,
    /// and lies apart from the others.
    #[test]
    fn blocks_hold_what_they_were_given() {
        let (mut live, mut r) = (Vec::<(*mut u8, Layout, u8)>::new(), 1u64);
        let mut next = |n: u64| {
            r ^= r << 13;
            r ^= r >> 7;
            r ^= r << 17;
            r % n
        };
        let holds = |p: *mut u8, n: usize, b: u8| (0..n).all(|i| unsafe { *p.add(i) } == b);
        for k in 0..200_000u64 {
            let b = k as u8 | 1;
            let size = 1 + match next(4) {
                0 => next(64),
                1 => next(1100),
                2 => next(5000),
                _ => next(140_000),
            } as usize;
            let l = Layout::from_size_align(size, 1 << next(6)).unwrap();
            unsafe {
                match next(3) {
                    0 if live.len() < 300 => {
                        let zero = next(2) == 0;
                        let p = if zero { Memory.alloc_zeroed(l) } else { Memory.alloc(l) };
                        assert!(p as usize % l.align() == 0 && (!zero || holds(p, size, 0)));
                        p.write_bytes(b, size);
                        live.push((p, l, b));
                    }
                    1 if !live.is_empty() => {
                        let i = next(live.len() as u64) as usize;
                        let (p, l, b) = live[i];
                        let q = Memory.realloc(p, l, size);
                        assert!(q as usize % l.align() == 0 && holds(q, size.min(l.size()), b));
                        q.write_bytes(b, size);
                        live[i] = (q, Layout::from_size_align(size, l.align()).unwrap(), b);
                    }
                    _ if !live.is_empty() => {
                        let i = next(live.len() as u64) as usize;
                        let (p, l, b) = live.swap_remove(i);
                        assert!(holds(p, l.size(), b));
                        Memory.dealloc(p, l);
                    }
                    _ => {}
                }
            }
        }
        for (p, l, b) in live {
            assert!(holds(p, l.size(), b))
        }
    }
    #[test]
    fn classes() {
        let mut last = 0;
        for n in 1..=SMALL {
            let (c, bytes) = class(n);
            assert!(c < CLASSES && bytes >= n && c >= last && bytes % 16 == 0 && class(bytes) == (c, bytes));
            last = c;
        }
        assert_eq!(last, CLASSES - 1);
    }
}
