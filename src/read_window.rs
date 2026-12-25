//! The file through a window that moves on: whole lines, and nothing kept.
use crate::kernel::*;
use std::io::{Read, Seek, SeekFrom};

/// Bytes that can be read before the first and after the last line of the window; after the last one they are 0.
pub const PRE: usize = 64;
pub const PAD: usize = 512;
/// Not longer than the reader's templates can count its lines at one go (`read_fast::STEPS`).
pub const SIZE: usize = 1 << 20;
/// No template and no step of the cursor passes over so many zeros.
pub const STOP: usize = 128;

pub struct Window {
    f: std::fs::File,
    buf: Vec<u8>, // PRE bytes, the data, PAD bytes
    /// the lines not read yet stand in buf[lo .. hi]
    pub lo: usize,
    pub hi: usize,
    have: usize,      // end of the data
    saved: [u8; PAD], // what stood at `hi`
    base: u64,        // place of buf[PRE] in the file
    eof: bool,
}
impl Window {
    pub fn new(f: std::fs::File) -> Window {
        let mut buf = vec![0; PRE + SIZE + PAD];
        // the templates compare a line together with the end of the line before it, which was read when the window
        // moved on
        buf[PRE - 2..PRE].copy_from_slice(b"}\n");
        Window { f, buf, lo: PRE, hi: PRE, have: PRE, saved: [0; PAD], base: 0, eof: false }
    }
    #[inline(always)]
    pub fn ptr(&self) -> *const u8 {
        self.buf.as_ptr()
    }
    /// Where the line begins that holds the byte before `at`, or that ends with it; not before `lo`.
    #[inline]
    pub fn line_before(&self, at: usize) -> usize {
        self.buf[self.lo..at].iter().rposition(|&b| b == b'\n').map_or(self.lo, |i| self.lo + i + 1)
    }
    /// The lines end in front of `at` for a while: what stands there is 0 as it is behind the window, until `go` puts it
    /// back.
    #[inline]
    pub fn stop(&mut self, at: usize) -> [u8; STOP] {
        let there = self.buf[at..at + STOP].try_into().unwrap();
        self.buf[at..at + STOP].fill(0);
        there
    }
    #[inline]
    pub fn go(&mut self, at: usize, there: [u8; STOP]) {
        self.buf[at..at + STOP].copy_from_slice(&there)
    }
    pub fn at(&self, a: usize, b: usize) -> &[u8] {
        &self.buf[a..b]
    }
    /// The place of `lo` in the file.
    #[inline]
    pub fn place(&self) -> u64 {
        self.base + (self.lo - PRE) as u64
    }
    pub fn seek(&mut self, to: u64) -> R<()> {
        self.f.seek(SeekFrom::Start(to)).map_err(|e| Stop::Decline(format!("cannot read: {e}")))?;
        (self.lo, self.hi, self.have, self.base, self.eof) = (PRE, PRE, PRE, to, false);
        self.saved = [0; PAD];
        Ok(())
    }
    /// All lines of the window are read: fetch the next ones. Every line in it ends with a newline, but for the last
    /// one of a file that does not. False: the file is at its end.
    #[cold]
    #[inline(never)]
    pub fn more(&mut self) -> R<bool> {
        debug_assert_eq!(self.lo, self.hi);
        self.buf[self.hi..self.hi + PAD].copy_from_slice(&self.saved);
        let rest = self.have - self.hi;
        self.buf.copy_within(self.hi..self.have, PRE);
        self.base += (self.hi - PRE) as u64;
        self.have = PRE + rest;
        self.lo = PRE;
        // A line longer than the window gets a longer one, but the lines after it do not: the templates can count the
        // lines of SIZE bytes at one go, and in a longer window every run would have to look for a place to stop
        // (`Kernel::run_some`).
        let mut end = PRE + SIZE;
        loop {
            // no line ends in what is there
            let from = self.have;
            if self.buf.len() < end + PAD {
                self.buf.resize(end + PAD, 0)
            }
            while self.have < end && !self.eof {
                match self.f.read(&mut self.buf[self.have..end]) {
                    Ok(0) => self.eof = true,
                    Ok(n) => self.have += n,
                    Err(e) if e.kind() == std::io::ErrorKind::Interrupted => {}
                    Err(e) => return decline(format!("cannot read: {e}")),
                }
            }
            if let Some(i) = self.buf[from..self.have].iter().rposition(|&b| b == b'\n') {
                self.hi = from + i + 1;
                break;
            }
            if self.eof {
                self.hi = self.have;
                break;
            }
            end = PRE + 2 * (end - PRE); // one line is longer than the window
        }
        self.saved.copy_from_slice(&self.buf[self.hi..self.hi + PAD]);
        self.buf[self.hi..self.hi + PAD].fill(0);
        Ok(self.hi > self.lo)
    }
}
