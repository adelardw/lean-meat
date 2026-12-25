//! The shape of an open node of the file: the node without the names of its loose variables. Two nodes of one shape are
//! the same tree with the same constants, levels and literals, and the i-th loose variable of one, counted from the
//! lowest, stands exactly where the i-th of the other stands. So two closures of them are the same term, letter by
//! letter, when each two variables with the same count stand for the same thing and the level parameters do
//! (`walk_flow.rs`, `f_shape`).
//!
//! A shape's number is made when the walk's comparison asks for it, once a run, from a table that keeps the whole key:
//! no hash decides anything. **Equal words are equal shapes; different words say nothing**: the closures may be equal all
//! the same (`g #0 #1` and `g #0 #0`, where both variables stand for one thing), and whoever asked goes on with the pair
//! as if it had not.
//!
//! The key of a node: the word of each child, its own kind, and which of its variables each child reads, by their count
//! (a set of bits). **The word of a node** (`SH`): closed, itself (a multiple of 4: here are the constants, levels,
//! literals); a variable, 1; else its shape's number (a multiple of 4, plus 2), or, where there is none to be had, its
//! own id plus 3: then the node is a shape of its own, and equal words are still equal shapes. So the lowest two bits
//! say what kind of word it is. All words are below 2^31: the kind of the node stands in bits 31 and 63 of the pair.
//!
//! What the key is made of (`a`, `b`, `c` of a projection, `tag`, `mask`, `range`) is written once, when the reader
//! makes the node. Nobody asks for a node with F_WIDE, whose mask says too much, or with more than `VARS` variables; no
//! node below one that is asked for has F_WIDE, for the flag goes up through every parent, and only the body of a
//! binder can have more variables: it is asked again.
use crate::heap::*;
use std::arch::x86_64::*;

/// Nodes of less `work` are compared as they are: a question costs more. A number for speed. The builds that test ask for
/// all, so that small forged files get here.
pub const LEAST: u8 = if cfg!(any(tiny, narrow, audit, flow_attack, flow_small)) { 0 } else { 4 };
/// By node: its word; 0: not made.
pub const SH: *mut u32 = SH_AT as *mut u32;
pub const SH_AT: usize = 0x3800_0000_0000;
/// The audit build gives numbers to the nodes its judge makes, too.
pub const SH_LEN: usize = if cfg!(audit) { 4 << 30 } else { F_MAX * 4 };
/// An aligned pair per slot. Looking up the two child words and
/// their variable ranks now touches a single cache line. Both are
/// still compared, and the number is still 4 * slot + 2.
#[inline(always)]
fn key(at: usize) -> (*mut u64, *mut u64) {
    let k = (KEYS_AT as *mut u64).wrapping_add(2 * at);
    (k, k.wrapping_add(1))
}
pub const KEYS_AT: usize = 0x3900_0000_0000;
/// The table has 2^14 to 2^25 places, by the size of the file (`room`): the keys spread over all of it, and each
/// page touched is work of the system.
pub const PLACES: usize = 1 << 25;
const _: () = assert!(PLACES < 1 << 28);
/// The places less one.
static mut LAST: usize = 0;
/// In assembly the probing cursor counts eight-byte words. PDEP
/// with this mask produces 2 * (hash & LAST) in one instruction.
static mut WORD_MASK: u32 = 0;
/// So many shapes at most, three quarters of the places; after that a node is a shape of its own.
static mut MOST: u32 = 0;
/// The places of a child's variables among the node's have 32 bits in the key. Below a node with so many variables
/// there are more only in the body of a binder.
pub const VARS: u32 = 32;
/// Added to a node's id: it has no number.
const ALONE: u32 = 3;
/// From here on the words of the judge's nodes that have no number (audit build; no file it reads has so many nodes).
const JUDGE: u32 = 1 << 30;
const VAR: u32 = 1;
/// Lambda, pi, projection: bit 31, bit 63, both. An application has neither.
const LAMBDA: u64 = 1 << 31;
const PRODUCT: u64 = 1 << 63;
/// Binders and projections nest this deep at most, below that there is no number: `make` does not look at the end of the
/// machine's stack, of which it may take this many frames of a few hundred bytes (under 1 MB of the 64 that are kept).
const DEEP: u32 = 2000;
/// Words of applications that wait for the word of a child, 3 at most for each.
const WAIT: usize = if cfg!(tiny) { 8 } else { 1 << 18 };
/// Beside the id in the stack: this application waits for its argument (above it the function's word and mask); for its
/// function: 0. END: nobody waits.
const ARG: u64 = 1;
const END: u64 = 2;
struct State {
    /// how many shapes there are
    shapes: u32,
    sp: usize,
    wait: [u64; WAIT + 4],
}
static mut STATE: State = State { shapes: 0, sp: 0, wait: [0; WAIT + 4] };

/// Is this condition switched off? Only in the build for the attack files (cfg flow_attack, BRK=name).
#[inline(always)]
pub fn broken(_rule: &str) -> bool {
    #[cfg(flow_attack)]
    {
        return std::env::var("BRK").map_or(false, |b| b.split(',').any(|b| b == _rule));
    }
    #[cfg(not(flow_attack))]
    false
}
/// `bytes`: size of the export. A shape that is asked for comes with 400 to 800 bytes of it (measured on five exports);
/// a file with more of them fills the table and is checked as if nobody had asked.
pub fn room(bytes: usize) {
    let places =
        if cfg!(any(tiny, flow_small)) { 16 } else { (bytes / 200).next_power_of_two().clamp(1 << 14, PLACES) };
    unsafe {
        LAST = places - 1;
        WORD_MASK = (LAST * 2) as u32;
        MOST = (places / 4 * 3) as u32;
    }
}
#[inline(always)]
fn sh(n: u32) -> *mut u32 {
    entry_of(SH, n)
}
/// The word of a node without a number.
#[inline(always)]
fn own(n: u32) -> u32 {
    if broken("sh_none") {
        return ALONE;
    }
    // the judge's nodes: words below 2^31 that no node of the file has; no key is made of them (`look_up`)
    if cfg!(audit) && n >= E0 {
        return n - E0 + JUDGE + ALONE;
    }
    n + ALONE
}
/// The word of a node that needs no table, kept; 0: it is made from its children.
#[inline(always)]
unsafe fn plain(n: u32) -> u32 {
    let r = nd(n);
    let v = if r.range == 0 {
        if cfg!(audit) && n >= E0 {
            own(n)
        } else if r.tag == NAT && broken("sh_number") || r.tag == STR && broken("sh_string") {
            r.tag as u32 * 4
        } else {
            n
        }
    } else if r.tag == BVAR {
        VAR
    } else {
        return 0;
    };
    *sh(n) = v;
    v
}
/// The word of an open node that is no variable and has none yet. An application waits in a stack of our own while its
/// function or its argument gets its word; nothing here goes deeper into the machine's stack but binders and
/// projections.
#[cfg(any(audit, flow_attack, tiny, narrow, flow_small))]
#[inline(never)]
unsafe fn make(mut n: u32, deep: u32, _base: u32) -> u32 {
    let s = &mut *std::ptr::addr_of_mut!(STATE);
    let stack = std::ptr::addr_of_mut!(s.wait) as *mut u64;
    let base = s.sp;
    let mut sp = base;
    *stack.add(sp) = END;
    'node: loop {
        // n has no word yet
        let mut r = nd(n);
        let (mut a, mut m);
        // the word made last and its mask
        let (mut v, mut all);
        if r.tag != APP || sp >= WAIT {
            s.sp = sp + 1;
            v = if deep == 0 || sp >= WAIT { own(n) } else { other(n, r, deep - 1, 0) };
            all = r.mask;
            *sh(n) = v;
            #[cfg(audit)]
            judge::given(n, v);
        } else {
            a = *sh(r.a);
            if a == 0 {
                a = plain(r.a);
                if a == 0 {
                    sp += 1;
                    *stack.add(sp) = n as u64;
                    n = r.a;
                    continue 'node;
                }
            }
            m = nd(r.a).mask;
            let mut b = *sh(r.b);
            if b == 0 {
                b = plain(r.b);
                if b == 0 {
                    *stack.add(sp + 1) = a as u64;
                    *stack.add(sp + 2) = m;
                    *stack.add(sp + 3) = n as u64 | ARG;
                    sp += 3;
                    n = r.b;
                    continue 'node;
                }
            }
            (v, all) = app(n, a, b, m, nd(r.b).mask);
        }
        // up: v is the word of the child somebody waits for
        loop {
            let t = *stack.add(sp);
            if t & 3 == 0 {
                sp -= 1;
                n = t as u32;
                r = nd(n);
                (a, m) = (v, all);
                let mut b = *sh(r.b);
                if b == 0 {
                    b = plain(r.b);
                    if b == 0 {
                        *stack.add(sp + 1) = a as u64;
                        *stack.add(sp + 2) = m;
                        *stack.add(sp + 3) = n as u64 | ARG;
                        sp += 3;
                        n = r.b;
                        continue 'node;
                    }
                }
                (v, all) = app(n, a, b, m, nd(r.b).mask);
            } else if t & ARG != 0 {
                n = t as u32 - ARG as u32;
                (a, m) = (*stack.add(sp - 2) as u32, *stack.add(sp - 1));
                sp -= 3;
                (v, all) = app(n, a, v, m, all);
            } else {
                s.sp = base;
                return v;
            }
        }
    }
}
/// The builds that test keep the plain version above; the others run the loop in machine code, the same keys and
/// words. The stack is the machine's: entries lie at rsp and above, the end of a call's stack is 3, and rbx is the
/// lowest rsp a node may be read at (the bound WAIT of condition 116(g), kept: at or below it a node is its own).
/// Registers: r8 nodes, r9 words, r10 keys (the two halves of a key in two arrays inside the 2^25 x 16 bytes at
/// KEYS_AT: 16 bytes per entry, 8 per word), r11 twice the slot mask, r13 shapes made,
/// r14 deep, r15 the node, rbp the mask made last, rax the word made last; rcx, rdx, rsi, rdi scratch. The stack entry
/// of a waiting node is its id (low bits 0), of a waiting argument its id | 1. A place is hash & LAST as in the plain
/// version, so the words are the same.
#[cfg(not(any(audit, flow_attack, tiny, narrow, flow_small)))]
extern "C" {
    #[link_name = "_ZN4main5shape4makeE"]
    fn make(n: u32, deep: u32, base: u32) -> u32;
}
#[cfg(not(any(audit, flow_attack, tiny, narrow, flow_small)))]
std::arch::global_asm!(r#"
    .globl _ZN4main5shape4makeE
    .type _ZN4main5shape4makeE, @function
    .p2align 5
_ZN4main5shape4makeE:
    push rbx
    push rbp
    push r13
    push r14
    push r15
    movabs r8, {nodes}
    movabs r9, {sh_at}
    movabs r10, {keys}
    mov r11d, dword ptr [rip + {last}]
    mov r13d, dword ptr [rip + {state} + {shapes_off}]
    mov r14d, esi
    mov r15d, edi
    push 3
    mov eax, edx
    shl rax, 3
    lea rbx, [rsp + rax - {wait8}]
    jmp .Ls_node
.Ls_descend_a:
    push r15
    mov r15d, eax
.Ls_node:
    cmp rsp, rbx
    jbe .Ls_nonapp
    cmp byte ptr [r8 + r15*8 + {o_tag}], {app}
    jne .Ls_nonapp
.Ls_app:
    mov eax, [r8 + r15*8 + {o_a}]
    mov ecx, [r9 + rax]
    test ecx, ecx
    jnz .Ls_a_known
    cmp word ptr [r8 + rax*8 + {o_range}], 0
    je .Ls_a_closed
    cmp byte ptr [r8 + rax*8 + {o_tag}], {app}
    je .Ls_descend_app
    cmp byte ptr [r8 + rax*8 + {o_tag}], {bvar}
    jne .Ls_descend_a
    mov ecx, 1
    mov [r9 + rax], ecx
    jmp .Ls_a_known
.Ls_a_closed:
    mov ecx, eax
    mov [r9 + rax], ecx
.Ls_a_known:
    mov rsi, [r8 + rax*8 + {o_mask}]
    mov edx, [r8 + r15*8 + {o_b}]
    mov eax, [r9 + rdx]
    test eax, eax
    jnz .Ls_b_known
    cmp word ptr [r8 + rdx*8 + {o_range}], 0
    je .Ls_b_closed
    cmp byte ptr [r8 + rdx*8 + {o_tag}], {bvar}
    jne .Ls_descend_b
    mov eax, 1
    mov [r9 + rdx], eax
    jmp .Ls_b_known
.Ls_b_closed:
    mov eax, edx
    mov [r9 + rdx], eax
.Ls_b_known:
    mov rbp, [r8 + rdx*8 + {o_mask}]
    shl rax, 32
    or rax, rcx
    mov rdx, rbp
    or rbp, rsi
    pext rcx, rsi, rbp
    pext rsi, rdx, rbp
    shl rsi, 32
    or rcx, rsi
    xor edx, edx
    crc32 rdx, rax
    crc32 rdx, rcx
    pdep edx, edx, r11d
    cmp [r10 + rdx*8], rax
    jne .Ls_not_k
    cmp [r10 + rdx*8 + {p_off}], rcx
    je .Ls_found
    jmp .Ls_advance
.Ls_descend_app:
    # The tag of the function was already tested. Preserve the same
    # waiting stack limit, including the frame that has just been added.
    push r15
    mov r15d, eax
    cmp rsp, rbx
    ja .Ls_app
    jmp .Ls_own
.Ls_descend_b:
    push rcx
    push rsi
    or r15d, 1
    push r15
    mov r15d, edx
    jmp .Ls_node
.Ls_nonapp:
    test r14d, r14d
    jz .Ls_own
    cmp rsp, rbx
    jbe .Ls_own
    lea edx, [r14 - 1]
    mov edi, r15d
    lea rsi, [r8 + r15*8]
    lea rcx, [rbx + 8]
    sub rcx, rsp
    sar rcx, 3
    add ecx, {wait}
    mov [rip + {state} + {shapes_off}], r13d
    push rsp
    push qword ptr [rsp]
    and rsp, -16
    call {other}
    mov rsp, [rsp + 8]
    mov eax, eax
    mov r13d, dword ptr [rip + {state} + {shapes_off}]
    movabs r8, {nodes}
    movabs r9, {sh_at}
    movabs r10, {keys}
    mov r11d, dword ptr [rip + {last}]
    mov rbp, [r8 + r15*8 + {o_mask}]
    mov [r9 + r15], eax
    jmp .Ls_up
.Ls_own:
    lea eax, [r15 + 3]
    mov rbp, [r8 + r15*8 + {o_mask}]
    mov [r9 + r15], eax
    jmp .Ls_up
.Ls_up_odd:
    test r15b, 2
    jnz .Ls_up_end
    lea r15d, [r15 - 1]
    pop rsi
    pop rcx
    shl rax, 32
    or rax, rcx
    mov rdx, rbp
    or rbp, rsi
    pext rcx, rsi, rbp
    pext rsi, rdx, rbp
    shl rsi, 32
    or rcx, rsi
    xor edx, edx
    crc32 rdx, rax
    crc32 rdx, rcx
    pdep edx, edx, r11d
    cmp [r10 + rdx*8], rax
    jne .Ls_not_k
    cmp [r10 + rdx*8 + {p_off}], rcx
    je .Ls_found
    jmp .Ls_advance
.Ls_up_descend_b:
    push rax
    push rbp
    or r15d, 1
    push r15
    mov r15d, edx
    jmp .Ls_node
.Ls_up_end:
    mov [rip + {state} + {shapes_off}], r13d
    pop r15
    pop r14
    pop r13
    pop rbp
    pop rbx
    ret
.Ls_new:
    cmp r13d, dword ptr [rip + {most}]
    je .Ls_full
    inc r13d
    mov [r10 + rdx*8], rax
    mov [r10 + rdx*8 + {p_off}], rcx
.Ls_found:
    lea eax, [rdx*2 + 2]
    mov [r9 + r15], eax
.Ls_up:
    pop r15
    test r15b, 1
    jnz .Ls_up_odd
    mov edx, [r8 + r15*8 + {o_b}]
    mov edi, [r9 + rdx]
    test edi, edi
    jnz .Ls_up_b_known
    cmp word ptr [r8 + rdx*8 + {o_range}], 0
    je .Ls_up_b_closed
    cmp byte ptr [r8 + rdx*8 + {o_tag}], {bvar}
    jne .Ls_up_descend_b
    mov edi, 1
    mov [r9 + rdx], edi
    jmp .Ls_up_b_known
.Ls_up_b_closed:
    mov edi, edx
    mov [r9 + rdx], edi
.Ls_up_b_known:
    mov rdx, [r8 + rdx*8 + {o_mask}]
    shl rdi, 32
    or rax, rdi
    mov rsi, rbp
    or rbp, rdx
    pext rcx, rsi, rbp
    pext rsi, rdx, rbp
    shl rsi, 32
    or rcx, rsi
.Ls_hash:
    xor edx, edx
    crc32 rdx, rax
    crc32 rdx, rcx
    pdep edx, edx, r11d
.Ls_probe:
    cmp [r10 + rdx*8], rax
    jne .Ls_not_k
    cmp [r10 + rdx*8 + {p_off}], rcx
    je .Ls_found
.Ls_not_k:
    cmp qword ptr [r10 + rdx*8], 0
    je .Ls_new
.Ls_advance:
    add edx, 2
    and edx, r11d
    jmp .Ls_probe
.Ls_full:
    lea eax, [r15 + 3]
    mov [r9 + r15], eax
    jmp .Ls_up
    .size _ZN4main5shape4makeE, . - _ZN4main5shape4makeE
"#,
    nodes = const BASE,
    sh_at = const SH_AT,
    keys = const KEYS_AT,
    last = sym WORD_MASK,
    p_off = const 8,
    most = sym MOST,
    state = sym STATE,
    shapes_off = const std::mem::offset_of!(State, shapes),
    other = sym other,
    o_tag = const std::mem::offset_of!(Rec, tag),
    o_range = const std::mem::offset_of!(Rec, range),
    o_a = const std::mem::offset_of!(Rec, a),
    o_b = const std::mem::offset_of!(Rec, b),
    o_mask = const std::mem::offset_of!(Rec, mask),
    wait = const WAIT,
    wait8 = const WAIT * 8,
    app = const APP,
    bvar = const BVAR,
);
/// The word of an application from those of its function and its argument, and its mask.
#[inline(always)]
unsafe fn app(n: u32, a: u32, b: u32, m: u64, o: u64) -> (u32, u64) {
    let all = m | o;
    let v = look_up(n, a as u64 | (b as u64) << 32, places(m, o, all));
    *sh(n) = v;
    #[cfg(audit)]
    judge::given(n, v);
    (v, all)
}
/// Which of the variables in `all` are those of the first child, and of the second.
#[inline(always)]
unsafe fn places(m: u64, o: u64, all: u64) -> u64 {
    (if broken("sh_p") { 0 } else { _pext_u64(m, all) }) | (if broken("sh_q") { 0 } else { _pext_u64(o, all) }) << 32
}
#[inline(always)]
unsafe fn word(n: u32, deep: u32, base: u32) -> u32 {
    let mut v = *sh(n);
    if v == 0 {
        v = plain(n)
    }
    if v == 0 {
        v = make(n, deep, base)
    }
    v
}
#[inline(never)]
unsafe extern "C" fn other(n: u32, r: &Rec, deep: u32, base: u32) -> u32 {
    match r.tag {
        LAM | PI => {
            let (m, o) = (nd(r.a).mask, nd(r.b).mask);
            // the binder adds a variable
            if o.count_ones() > VARS && !broken("sh_body") {
                return own(n);
            }
            let (a, b) = (word(r.a, deep, base), word(r.b, deep, base));
            let k = if broken("sh_kind") {
                0
            } else if r.tag == LAM {
                LAMBDA
            } else {
                PRODUCT
            };
            // whether the body reads the binder's own variable, its lowest one, needs no bit: its shape says how many
            // variables it has, and the places how many of them are the node's
            look_up(n, a as u64 | (b as u64) << 32 | k, places(m, o >> 1, r.mask))
        }
        PROJ => {
            // the term reads what the node reads
            let (name, field) =
                (if broken("sh_name") { 0 } else { r.a as u64 }, if broken("sh_field") { 0 } else { r.b as u64 });
            look_up(n, word(r.c, deep, base) as u64 | LAMBDA | PRODUCT, name | field << 32)
        }
        // a `let`
        _ => own(n),
    }
}
#[inline(always)]
unsafe fn look_up(n: u32, k: u64, p: u64) -> u32 {
    #[cfg(audit)]
    if nd(n).flags & F_WIDE != 0 {
        limit("AUDIT: shape: a wide node below one that is not")
    }
    // the judge's nodes are dropped and their ids given out again: a key made of them would outlive them
    let judged = |w: u64| w as u32 & 3 == ALONE && w as u32 & 0x7fff_ffff > JUDGE;
    if cfg!(audit) && (judged(k) || judged(k >> 32)) {
        return own(n);
    }
    let mut at = _mm_crc32_u64(_mm_crc32_u64(0, k), p) as usize & LAST;
    loop {
        let (x, y) = key(at);
        if *x == k && *y == p {
            break;
        }
        if *x == 0 {
            let s = &mut *std::ptr::addr_of_mut!(STATE);
            if s.shapes == MOST || broken("sh_full") && s.shapes > 9 {
                return if broken("sh_full") { 6 } else { own(n) };
            }
            s.shapes += 1;
            (*x, *y) = (k, p);
            break;
        }
        at = (at + 1) & LAST;
    }
    at as u32 * 4 + 2
}
/// The node `c` has the word `w`, it having none? `w` closed: `c` must be that node; a variable: `c` a variable; a
/// shape's number: `c` is claimed (`SH[c] = w`) and put in the list at `len` for its key to be compared. False: it
/// has not.
#[cfg(any(audit, flow_attack, tiny, narrow, flow_small))]
#[inline(always)]
unsafe fn match_zero(list: *mut [u32; 2], len: &mut usize, c: u32, w: u32) -> bool {
    match w & 3 {
        0 => c == w,
        1 => {
            let r = nd(c);
            r.tag == BVAR && r.range != 0
        }
        2 => {
            if *len >= WAIT + 4 {
                return false;
            }
            *sh(c) = w;
            (*list.add(*len))[0] = c;
            *len += 1;
            true
        }
        _ => false,
    }
}
/// The node `c` has the word `w`? `cur` is its word before (0: none).
#[cfg(any(audit, flow_attack, tiny, narrow, flow_small))]
#[inline(always)]
unsafe fn match_child(list: *mut [u32; 2], len: &mut usize, c: u32, w: u32, cur: u32) -> bool {
    if cur != 0 {
        return cur == w;
    }
    match_zero(list, len, c, w)
}
/// A binder or a projection of the match: the key of `w` must be of its kind and its children match. The length of
/// the list after it, with `FAIL` set when it does not match.
#[cfg(any(audit, flow_attack, tiny, narrow, flow_small))]
#[inline(never)]
#[cold]
unsafe fn match_other(r: &Rec, k: u64, p: u64, list: *mut [u32; 2], mut len: usize) -> usize {
    let kind = k & (LAMBDA | PRODUCT);
    if r.tag == LAM || r.tag == PI {
        let lam = r.tag == LAM;
        let (wa, wb) = ((k as u32) & 0x7fff_ffff, ((k >> 32) as u32) & 0x7fff_ffff);
        let (m, o) = (nd(r.a).mask, nd(r.b).mask);
        if kind != if lam { LAMBDA } else { PRODUCT }
            || o.count_ones() > VARS && !broken("sh_body")
            || places(m, o >> 1, r.mask) != p
            || !match_child(list, &mut len, r.a, wa, *sh(r.a))
            || !match_child(list, &mut len, r.b, wb, *sh(r.b))
        {
            return len | FAIL;
        }
        len
    } else if r.tag == PROJ {
        let name = if broken("sh_name") { 0 } else { r.a as u64 };
        let field = if broken("sh_field") { 0 } else { r.b as u64 };
        if kind != LAMBDA | PRODUCT
            || name | field << 32 != p
            || !match_child(list, &mut len, r.c, (k as u32) & 0x7fff_ffff, *sh(r.c))
        {
            return len | FAIL;
        }
        len
    } else {
        len | FAIL
    }
}
/// Set in the length `match_other` returns when it does not match.
#[cfg(any(audit, flow_attack, tiny, narrow, flow_small))]
const FAIL: usize = 1 << (usize::BITS - 1);
/// The words given are taken back: false. The entries before `i` and the one at `i` are walked from their first node to
/// their last, down the functions; of those behind it only the first node has a word.
#[inline(never)]
#[cold]
unsafe extern "C" fn match_fail(list: *const [u32; 2], i: usize, len: usize) -> bool {
    for j in 0..len {
        let [mut n, last] = *list.add(j);
        *sh(n) = 0;
        while j <= i && n != last {
            n = nd(n).a;
            *sh(n) = 0;
        }
    }
    false
}
/// A kind's bit in a half of a key. The kind of a key is in the top bits of its two halves, and `match_key` compares each
/// half whole, or asks `is_number` before a child gets it: a key of another kind matches nowhere.
const KIND: u32 = LAMBDA as u32;
/// The word of a shape's number, and no kind's bit beside it.
#[cfg(any(audit, flow_attack, tiny, narrow, flow_small))]
#[inline(always)]
fn is_number(w: u32) -> bool {
    w.wrapping_sub(2) & (KIND | 3) == 0
}
/// The child `c` without a word against `w`, which is no shape's number: closed or a variable. A kind's bit in `w`: no.
#[cfg(any(audit, flow_attack, tiny, narrow, flow_small))]
#[inline(never)]
#[cold]
unsafe fn match_leaf(c: u32, w: u32) -> bool {
    let r = nd(c);
    c == w && !(cfg!(audit) && c >= E0) || w == VAR && r.tag == BVAR && r.range != 0
}
/// The node `n` has the shape of the word `w` (a shape's number)? If so, every node below it without a word gets the
/// word its place in the key of `w` says, and true is returned. If not, every word given is taken back and false is
/// returned; `make(n)` then makes the words of before. Each node that gets a word is compared with the key of that word;
/// the tree has no cycle, so when all hold, by induction from below each word is right.
///
/// The walk goes down the functions, the function of an application next in hand; an argument that gets a word waits in
/// the list (`STATE.wait`, the bound of `make`'s stack; full: fail). An entry: the node a walk begins at, and the last
/// one below it that got a word on the way, written when that walk stops. A binder or a projection stops it, too, and
/// its children wait.
///
/// What it builds on: no word is 0; a word with the lowest bits 0 stands at a closed node only, and is that node; an
/// application's key whose first child has a number has places for it, which are not 0 (`places` of its mask in one that
/// holds it).
#[cfg(any(audit, flow_attack, tiny, narrow, flow_small))]
#[inline(never)]
unsafe fn match_key(mut n: u32, mut w: u32) -> bool {
    let s = &mut *std::ptr::addr_of_mut!(STATE);
    let list = std::ptr::addr_of_mut!(s.wait) as *mut [u32; 2];
    *sh(n) = w;
    (*list)[0] = n;
    let (mut i, mut len) = (0usize, 1usize);
    let mut m = nd(n).mask;
    let good = loop {
        let r = nd(n);
        // the key of w = 4 * place + 2 (`key`)
        let k = key(w as usize >> 2).0 as *const u32;
        if r.tag == APP {
            let (a, b) = (r.a, r.b);
            let ma = nd(a).mask;
            if places(ma, nd(b).mask, m) != *(k as *const u64).add(1) {
                break false;
            }
            let c = *sh(b);
            if c != *k.add(1) {
                let hi = *k.add(1);
                if c != 0 {
                    break false;
                }
                if is_number(hi) && len < WAIT + 4 {
                    *sh(b) = hi;
                    (*list.add(len))[0] = b;
                    len += 1;
                } else if is_number(hi) || !match_leaf(b, hi) {
                    break false;
                }
            }
            let (c, lo) = (*sh(a), *k);
            // `lo` a number and `a` without a word, in one question. A closed `a` has a word with the lowest two bits 0,
            // too, but does not come here with a number for `lo`: its places are 0
            if (lo.wrapping_sub(2) | c) & (KIND | 3) == 0 {
                *sh(a) = lo;
                (n, w, m) = (a, lo, ma);
                continue;
            }
            if c != lo && (c != 0 || !match_leaf(a, lo)) {
                break false;
            }
        } else {
            let l = match_other(r, *(k as *const u64), *(k as *const u64).add(1), list, len);
            len = l & !FAIL;
            if l & FAIL != 0 {
                break false;
            }
        }
        (*list.add(i))[1] = n;
        i += 1;
        if i == len {
            break true;
        }
        n = (*list.add(i))[0];
        w = *sh(n);
        m = nd(n).mask;
    };
    if !good {
        (*list.add(i))[1] = n;
        return match_fail(list, i, len);
    }
    #[cfg(audit)]
    for j in 0..len {
        let [mut n, last] = *list.add(j);
        loop {
            judge::given(n, *sh(n));
            judge::key_of(n);
            if n == last {
                break;
            }
            n = nd(n).a
        }
    }
    true
}
/// The builds that test keep the plain version above; the others walk in machine code, with the same answers, words and
/// entries. Registers: r8 nodes, r9 words, r10 the keys less 8 (`r10 + 4 * w` is the key of w); rdi the entry in hand and
/// r11 the end of the list, in bytes; rsi the word of the node in hand; rbp the argument; r12 scratch. The node in hand,
/// its function and their masks: rax, rdx, rcx, rbx in the step numbered 0, changed about in the step numbered 1, so
/// that going down moves nothing. Each step falls into the other one. The callers owe nothing for the upper halves of
/// the two words they pass: both are cleared first, and every later word is loaded whole.
/// A binder or a projection takes its kind's bit out of the key first (it must be there; the other half's, if there is
/// one, meets a word without) and then asks for its children as `match_child` does. It reads the masks of `a` and `b`
/// before the tag is asked: whatever they are in another kind of node (an index, a name, a half of a number), each is
/// 32 bits, and the table of nodes is mapped for all of them (tables.rs); no answer is given before the tag.
#[cfg(not(any(audit, flow_attack, tiny, narrow, flow_small)))]
extern "C" {
    #[link_name = "_ZN4main5shape9match_keyE"]
    fn match_key(n: u32, w: u32) -> bool;
}
#[cfg(not(any(audit, flow_attack, tiny, narrow, flow_small)))]
std::arch::global_asm!(r#"
// the child c, whose word must be w: on to .Lk_ok, or out at the end
.macro LKE_KCHILD c, c32, w32, l
    mov r12d, [r9 + \c]
    cmp r12d, \w32
    je .Lk_ok\l
    LKE_KGIVE \c, \c32, \w32, \l
.endm
// the same, when its word is in r12d and is not w: r12d is written
.macro LKE_KGIVE c, c32, w32, l
    test r12d, r12d
    jne .Lk_fail\l
    lea r12d, [\w32 - 2]
    test r12d, {kind} | 3
    jne .Lk_leaf\l
    cmp r11, {end}
    jae .Lk_fail\l
    mov [r9 + \c], \w32
    mov [{state} + {list} + r11], \c32
    add r11, 8
    jmp .Lk_ok\l
.Lk_leaf\l:
    cmp \c32, \w32
    je .Lk_ok\l
    cmp \w32, {var}
    jne .Lk_fail\l
    cmp byte ptr [r8 + \c*8 + {o_tag}], {bvar}
    jne .Lk_fail\l
    cmp word ptr [r8 + \c*8 + {o_range}], 0
    jne .Lk_ok\l
.Lk_fail\l:
.endm
// n, its function f and their masks; s: this step; what follows is the other step, or the way to it
.macro LKE_KSTEP n, n32, f, f32, m, m32, o, o32, s
    cmp byte ptr [r8 + \n*8 + {o_tag}], {app}
    jne .Lk_other\s
.Lk_app\s:
    mov \f32, [r8 + \n*8 + {o_a}]
    mov ebp, [r8 + \n*8 + {o_b}]
    mov \o, [r8 + \f*8 + {o_mask}]
    mov r12, [r8 + rbp*8 + {o_mask}]
    pext r12, r12, \m
    pext \m, \o, \m
    shl r12, 32
    or r12, \m
    cmp r12, [r10 + rsi*4 + {places}]
    jne .Lk_no\s
    mov r12d, [r9 + rbp]
    cmp r12d, [r10 + rsi*4 + 4]
    jne .Lk_arg\s
.Lk_ok\s:
    mov esi, [r10 + rsi*4]
    lea r12d, [rsi - 2]
    or r12d, [r9 + \f]
    test r12d, {kind} | 3
    jne .Lk_stop\s
    mov [r9 + \f], esi
.endm
// the ways out of a step
.macro LKE_KREST n, n32, f, f32, m, m32, o, o32, s
.Lk_arg\s:
    mov \m32, [r10 + rsi*4 + 4]
    LKE_KGIVE rbp, ebp, \m32, \s
    jmp .Lk_no\s
.Lk_stop\s:
    cmp esi, [r9 + \f]
    je .Lk_end\s
    cmp dword ptr [r9 + \f], 0
    jne .Lk_no\s
    cmp \f32, esi
    je .Lk_end\s
    cmp esi, {var}
    jne .Lk_no\s
    cmp byte ptr [r8 + \f*8 + {o_tag}], {bvar}
    jne .Lk_no\s
    cmp word ptr [r8 + \f*8 + {o_range}], 0
    je .Lk_no\s
.Lk_end\s:
.Lk_okb\s:
.Lk_okc\s:
    mov [{state} + {list} + 4 + rdi], \n32
    add rdi, 8
    cmp rdi, r11
    je .Lk_yes
    mov eax, [{state} + {list} + rdi]
    mov esi, [r9 + rax]
    mov rcx, [r8 + rax*8 + {o_mask}]
    cmp byte ptr [r8 + rax*8 + {o_tag}], {app}
    je .Lk_app0
    jmp .Lk_other0
.Lk_no\s:
    mov [{state} + {list} + 4 + rdi], \n32
    jmp .Lk_fail
.Lk_other\s:
    mov \f32, [r8 + \n*8 + {o_a}]
    mov ebp, [r8 + \n*8 + {o_b}]
    cmp byte ptr [r8 + \n*8 + {o_tag}], {proj}
    je .Lk_proj\s
    mov r12, [r8 + rbp*8 + {o_mask}]
    popcnt \o, r12
    cmp \o32, {vars}
    ja .Lk_no\s
    shr r12
    mov \o, [r8 + \f*8 + {o_mask}]
    pext r12, r12, \m
    pext \m, \o, \m
    shl r12, 32
    or r12, \m
    cmp r12, [r10 + rsi*4 + {places}]
    jne .Lk_no\s
    mov rsi, [r10 + rsi*4]
    cmp byte ptr [r8 + \n*8 + {o_tag}], {lam}
    jne .Lk_pi\s
    btr rsi, {lam_bit}
    jnc .Lk_no\s
    jmp .Lk_two\s
.Lk_pi\s:
    cmp byte ptr [r8 + \n*8 + {o_tag}], {pi}
    jne .Lk_no\s
    btr rsi, {pi_bit}
    jnc .Lk_no\s
.Lk_two\s:
    mov \m32, esi
    LKE_KCHILD \f, \f32, \m32, a\s
    jmp .Lk_no\s
.Lk_oka\s:
    shr rsi, 32
    LKE_KCHILD rbp, ebp, esi, b\s
    jmp .Lk_no\s
.Lk_proj\s:
    mov r12, [r8 + \n*8 + {o_a}]
    cmp r12, [r10 + rsi*4 + {places}]
    jne .Lk_no\s
    cmp dword ptr [r10 + rsi*4 + 4], {kind}
    jne .Lk_no\s
    mov esi, [r10 + rsi*4]
    btr esi, {lam_bit}
    jnc .Lk_no\s
    mov \f32, [r8 + \n*8 + {o_c}]
    LKE_KCHILD \f, \f32, esi, c\s
    jmp .Lk_no\s
.endm
    .globl _ZN4main5shape9match_keyE
    .type _ZN4main5shape9match_keyE, @function
    .p2align 5
_ZN4main5shape9match_keyE:
    push rbx
    push rbp
    push r12
    movabs r8, {nodes}
    movabs r9, {sh_at}
    movabs r10, {keys} - 8
    mov eax, edi
    mov esi, esi
    xor edi, edi
    mov r11d, 8
    mov [r9 + rax], esi
    mov [{state} + {list}], eax
    mov rcx, [r8 + rax*8 + {o_mask}]
    LKE_KSTEP rax, eax, rdx, edx, rcx, ecx, rbx, ebx, 0
    LKE_KSTEP rdx, edx, rax, eax, rbx, ebx, rcx, ecx, 1
    cmp byte ptr [r8 + rax*8 + {o_tag}], {app}
    je .Lk_app0
    jmp .Lk_other0
    LKE_KREST rax, eax, rdx, edx, rcx, ecx, rbx, ebx, 0
    LKE_KREST rdx, edx, rax, eax, rbx, ebx, rcx, ecx, 1
.Lk_yes:
    mov eax, 1
    pop r12
    pop rbp
    pop rbx
    ret
.Lk_fail:
    mov rsi, rdi
    shr rsi, 3
    mov rdx, r11
    shr rdx, 3
    lea rdi, [{state} + {list}]
    pop r12
    pop rbp
    pop rbx
    jmp {fail}
    .size _ZN4main5shape9match_keyE, . - _ZN4main5shape9match_keyE
"#,
    nodes = const BASE,
    sh_at = const SH_AT,
    keys = const KEYS_AT,
    places = const 8,
    state = sym STATE,
    list = const std::mem::offset_of!(State, wait),
    end = const (WAIT + 4) * 8,
    fail = sym match_fail,
    o_tag = const std::mem::offset_of!(Rec, tag),
    o_range = const std::mem::offset_of!(Rec, range),
    o_a = const std::mem::offset_of!(Rec, a),
    o_b = const std::mem::offset_of!(Rec, b),
    o_c = const std::mem::offset_of!(Rec, c),
    o_mask = const std::mem::offset_of!(Rec, mask),
    kind = const KIND,
    lam_bit = const LAMBDA.trailing_zeros(),
    pi_bit = const PRODUCT.trailing_zeros(),
    var = const VAR,
    vars = const VARS,
    app = const APP,
    lam = const LAM,
    pi = const PI,
    proj = const PROJ,
    bvar = const BVAR,
);
#[cfg(not(any(audit, flow_attack, tiny, narrow, flow_small)))]
const _: () = assert!(std::mem::offset_of!(Rec, b) == std::mem::offset_of!(Rec, a) + 4);
/// Two open nodes of the file that are no variables: have they one shape? False says nothing. `done`: the end of the
/// nodes that stay (`Facts::done`). Those behind it may be dropped, and their ids given out again (`read_again`,
/// `take_back`), while a word once made is never dropped: none is made for them. What a node is made of comes before it.
#[inline(always)]
pub unsafe fn one_shape(x: u32, y: u32, done: u32) -> bool {
    let (mut s, mut z) = (*sh(x), *sh(y));
    if s == 0 {
        if early(x, done) {
            return false;
        }
        if z & 3 == 2 && match_key(x, z) {
            return true;
        }
        s = make(x, DEEP, 0)
    }
    if z == 0 {
        if early(y, done) {
            return false;
        }
        if s & 3 == 2 && match_key(y, s) {
            return true;
        }
        z = make(y, DEEP, 0)
    }
    s == z
}
/// For the planted error `none` of alike.rs: this node has no number.
pub fn alone(n: u32) -> bool {
    unsafe { *sh(n) & 3 == ALONE }
}
#[inline(always)]
fn early(n: u32, done: u32) -> bool {
    // the judge's nodes: see `forget`
    let e = n >= done && !(cfg!(audit) && n >= E0) && !broken("sh_done");
    if cfg!(audit) && e {
        limit("AUDIT: shape: a node of a declaration that has not begun")
    }
    e
}

/// The judge of the numbers, in the audit build only: both trees are walked side by side, with no mask, no table and no
/// `work`. Every number given is judged against the first node that got it.
#[cfg(audit)]
pub mod judge {
    use super::*;
    use std::collections::{BTreeMap, HashSet};
    /// Steps of one judgement; what is larger is counted, not believed.
    const FUEL: usize = 4000;
    /// by the count of a shape: the first node that got its number
    static mut FIRST: Vec<u32> = Vec::new();
    /// numbers given; of them to a second node; judged to the end; yeses of `f_shape` judged to the end; questions the
    /// walk did not ask; yeses to them
    pub static mut COUNT: [u64; 6] = [0; 6];
    #[allow(static_mut_refs)]
    pub fn given(n: u32, v: u32) {
        let first = unsafe { &mut FIRST };
        unsafe { COUNT[0] += 1 }
        if v == own(n) {
            return;
        }
        if v & 3 != 2 {
            limit("AUDIT: shape: a word that is no number")
        }
        let i = v as usize >> 2;
        if first.len() <= i {
            first.resize(i + 1, 0)
        }
        if first[i] == 0 {
            first[i] = n;
            return;
        }
        unsafe { COUNT[1] += 1 }
        match variables(n, first[i]) {
            None => {}
            Some(None) => limit(&format!("AUDIT: shape: nodes {n} and {} are given one number", first[i])),
            Some(Some(_)) => unsafe { COUNT[2] += 1 },
        }
    }
    /// `match_key` gave `n` its word: is the key of that word the whole key of `n`, places too?
    pub fn key_of(n: u32) {
        let (r, w) = (nd(n), unsafe { *sh(n) });
        let word = |c: u32| {
            let r = nd(c);
            (if r.range == 0 {
                c
            } else if r.tag == BVAR {
                VAR
            } else {
                unsafe { *sh(c) }
            }) as u64
        };
        let two = |under: u32, kind: u64| unsafe {
            (word(r.a) | word(r.b) << 32 | kind, places(nd(r.a).mask, nd(r.b).mask >> under, r.mask))
        };
        let mine = {
            match r.tag {
                APP => two(0, 0),
                LAM => two(1, LAMBDA),
                PI => two(1, PRODUCT),
                _ => (word(r.c) | LAMBDA | PRODUCT, r.a as u64 | (r.b as u64) << 32),
            }
        };
        let (k, p) = key(w as usize >> 2);
        if w & 3 != 2 || unsafe { (*k, *p) } != mine {
            limit(&format!("AUDIT: shape: node {n} has a word whose key is another"))
        }
    }
    /// Some(None): two different trees, or their variables do not go together in their order. Else the pairs of
    /// variables that stand in the same places. None: too large.
    pub fn variables(x: u32, y: u32) -> Option<Option<Vec<(u32, u32)>>> {
        let (mut todo, mut met, mut vars) = (vec![(x, y, 0)], HashSet::new(), BTreeMap::new());
        while let Some((x, y, d)) = todo.pop() {
            if !met.insert((x, y, d)) {
                continue;
            }
            if met.len() > FUEL {
                return None;
            }
            let (r, q) = (nd(x), nd(y));
            if r.tag != q.tag {
                return Some(None);
            }
            match r.tag {
                BVAR if r.a < d || q.a < d => {
                    if r.a != q.a {
                        return Some(None);
                    }
                }
                BVAR => {
                    if *vars.entry(r.a - d).or_insert(q.a - d) != q.a - d {
                        return Some(None);
                    }
                }
                APP => todo.extend([(r.a, q.a, d), (r.b, q.b, d)]),
                LAM | PI => todo.extend([(r.a, q.a, d), (r.b, q.b, d + 1)]),
                LET => todo.extend([(r.a, q.a, d), (r.b, q.b, d), (r.c, q.c, d + 1)]),
                PROJ => {
                    if (r.a, r.b) != (q.a, q.b) {
                        return Some(None);
                    }
                    todo.push((r.c, q.c, d))
                }
                SORT if r.a != q.a => return Some(None),
                CONST if (r.a, r.b) != (q.a, q.b) => return Some(None),
                SORT | CONST => {}
                _ if x != y => return Some(None),
                _ => {}
            }
        }
        let v: Vec<_> = vars.into_iter().collect();
        Some(if v.windows(2).all(|w| w[0].1 < w[1].1) { Some(v) } else { None })
    }
    /// The engine's nodes are dropped: so are the numbers of those the judge made. The shapes stay true.
    #[allow(static_mut_refs)]
    pub fn forget(end: u32) {
        // the words of closed ones and of nodes of their own are kept, too
        for n in ids(E0, end) {
            unsafe { *sh(n) = 0 }
        }
        for f in unsafe { FIRST.iter_mut() } {
            if *f >= E0 {
                *f = 0
            }
        }
    }
    #[allow(static_mut_refs)]
    pub fn report() {
        let [given, second, judged, yes, crosswise, theirs] = unsafe { COUNT };
        eprintln!("shape: numbers given {given}, to a second node {second}, judged {judged}; yeses judged {yes}; asked crosswise {crosswise}, yes {theirs}")
    }
}
