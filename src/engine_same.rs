//! Engine: two spines of one constant, in machine code. It answers the pair met most of all questions of `e_conv`, and
//! gives every other to `lke_far` of `engine_far.rs`. `e_conv_far` of `engine_conv.rs` asks the same rules in the same
//! order: it is the plain way beside both, and whatever is rare here goes on there from the start.
//!
//! `lke_conv`: a and b in the classes x and y, which differ. First both spines are walked down together to a common
//! part; the parts of the spines whose arguments are not in one class stay on the machine's stack. None: equal. Else what
//! `e_conv_far` with `e_conv_first` and `e_probe` does: the memo of what is different, a step, the memo of what was
//! compared in vain, the budget of the constant, the arguments, the first one first.
//!
//! What makes the answer right:
//!  1. A yes before any memo, step or limit is asked (nothing on the stack): both spines come down to one node, and each
//!     pair of arguments passed is one node or in one class. "Same class" is a true yes at any time (condition 88).
//!     8 goes before it: a yes is asked for only where nothing would have been computed.
//!  2. Two spines have as many arguments if their records say the same number and it is below `NARGS_MAX`; so they reach
//!     their heads together. Two head nodes of one constant that are not one node go the plain way.
//!  3. A yes after the arguments were asked is a yes only if no limit was hit and the constant's own budget did not run
//!     out: `over` is asked in the end, and if it is set, or an argument is different, `conv_rest` says what that means.
//!  4. No "no" is made here but the one that stands in `neg` for this very pair of classes, and the "no" of a limit
//!     (`over`), with which nobody may write anything (condition 43).
//!  5. Positions of `pmask` are left out only for a constant with S_TELE and at most `arity` arguments (16, 39); then
//!     `conv_rest` or the end is reached with all others equal.
//!  6. The class of an argument is looked for again when its turn comes: the arguments before it may have united it.
//!  8. Where Lean's kernel computes a number before it looks at arguments, equal arguments are no yes (127). Those pairs go
//!     the plain way before any answer is given here: a recursor, `Quot.lift` and `Quot.ind` (they never have S_TELE, but
//!     S_TELE_REC; their arguments are compared under a limit, `B_REC`, which is not known here), two closed
//!     definitions, and whatever has no constant at its head. For what is left (a constructor, an axiom, a type, a
//!     definition with a variable in it) `e_probe_yes` has nothing to follow.
//!  7. The machine's stack is asked before every question (`sp_min`; a frame here is under 1.2 KB), as in `e_deep`.
use crate::engine::*;
use crate::heap::*;
use crate::info::*;
use crate::kernel::*;
use std::mem::offset_of;

/// So many arguments at most: the bits of `pmask`, and the byte that counts them is exact.
const SPINE: u32 = if (NARGS_MAX as u32) < 64 { NARGS_MAX as u32 - 1 } else { 63 };

extern "C" {
    // whole words: nobody promises the upper half of a u32
    fn lke_conv(k: *mut Kernel, a: u64, b: u64, x: u64, y: u64) -> u32;
}
/// See `e_conv_after`.
#[inline(never)]
extern "C" fn conv_rest(k: *mut Kernel, ab: u64, xy: u64, lim: u64, all: u32) -> u32 {
    let k = the_kernel(k);
    let (a, b, x, y) = ((ab >> 32) as u32, ab as u32, (xy >> 32) as u32, xy as u32);
    k.e_conv_after(a, b, x, y, lim, all) as u32
}
/// Audit build: the questions about arguments, so that every yes of the machine code is judged by the plain rules.
#[cfg(audit)]
#[inline(never)]
extern "C" fn conv_again(k: *mut Kernel, a: u32, b: u32, x: u32, y: u32) -> u32 {
    let k = the_kernel(k);
    k.e_conv_new(a, b, x, y) as u32
}
#[cfg(not(audit))]
use lke_conv as conv_again;

impl Kernel {
    /// x and y stand for the classes of a and b, and differ.
    #[inline(always)]
    pub(crate) fn e_conv_new(&mut self, a: u32, b: u32, x: u32, y: u32) -> bool {
        // a question that the audit made up may be dropped half way, and nothing can unwind through the machine code
        #[cfg(audit)]
        if crate::engine_audit::MADE_UP.get() {
            return !self.en.over && self.e_conv_far(a, b, x, y, false);
        }
        let r = unsafe { lke_conv(self, a as u64, b as u64, x as u64, y as u64) } != 0;
        #[cfg(audit)]
        if r {
            self.audit_nodes("spines in machine code", a, b)
        }
        r
    }
}

std::arch::global_asm!(r"
# rdi: the kernel, rsi: a, rdx: b, rcx: x, r8: y; r9: nodes, r11: what is remembered of them
# frame: rbp - 8 kernel, - 16 a and x: [a, x], - 24 [b, y], - 32 the limit of before (steps + left), - 40 `pmask`, 0, then the pairs
    .globl lke_conv
    .p2align 6
lke_conv:
    cmp byte ptr [rdi + {over}], 0
    jne .Lconv_no0
    movabs r9, {nodes}
    mov eax, [r9 + rsi*8 + {o_tag}]
    mov r10d, [r9 + rdx*8 + {o_tag}]
    cmp al, {app}
    jne {far}
    xor r10d, eax
    test r10d, 0x00FF00FF
    jnz {far}
    shr eax, 16
    movzx eax, al
    cmp eax, {spine}
    ja {far}
    mov eax, [r9 + rsi*8 + {o_head}]
    cmp eax, [r9 + rdx*8 + {o_head}]
    jne {far}
    push rbp
    mov rbp, rsp
    sub rsp, 48
    mov [rbp - 8], rdi
    mov [rbp - 16], esi
    mov [rbp - 12], ecx
    mov [rbp - 24], edx
    mov [rbp - 20], r8d
    mov qword ptr [rbp - 48], 0
    movabs r11, {memos}
    # ---- down both spines: rsi, rdx
.Lconv_walk:
    mov eax, [r9 + rsi*8 + 12]
    mov r10d, [r9 + rdx*8 + 12]
    cmp eax, r10d
    je .Lconv_down
    mov edi, [r11 + rax*4 + {o_uf}]
    or edi, [r11 + r10*4 + {o_uf}]
    jnz .Lconv_find
.Lconv_keep:
    push rsi
    push rdx
.Lconv_down:
    mov esi, [r9 + rsi*8 + 8]
    mov edx, [r9 + rdx*8 + 8]
    cmp esi, edx
    jne .Lconv_walk
    # ---- one node below. rcx, r8 are x and y
.Lconv_ask:
    mov rdi, [rbp - 8]
    mov esi, [rbp - 16]
    mov edx, [rbp - 24]
    mov eax, [r9 + rsi*8 + {o_head}]
    cmp byte ptr [r9 + rax*8 + {o_tag}], {con}
    jne .Lconv_far
    mov eax, [r9 + rax*8 + 8]
    shl rax, 6
    movabs r10, {infos}
    add r10, rax
    test byte ptr [r10 + {i_seen}], {s_tele}
    jz .Lconv_far
    # closed numbers are computed first: the plain way
    movzx eax, word ptr [r9 + rsi*8 + {o_cell}]
    or ax, [r9 + rdx*8 + {o_cell}]
    jnz 1f
    cmp byte ptr [r10 + {i_kind}], {k_def}
    je .Lconv_far
1:  cmp qword ptr [rsp], 0
    je .Lconv_one
    cmp rsp, [rdi + {sp_min}]
    jb .Lconv_far
    cmp dword ptr [rdi + {ptop}], {pmax}
    ja .Lconv_far
    # the pair of classes, the smaller one in the high half: known to be different?
    shl rcx, 32
    or rcx, r8
    rorx rax, rcx, 32
    cmp rcx, rax
    cmova rcx, rax
    movabs r11, 0x9E3779B97F4A7C15
    mov rax, rcx
    imul rax, r11
    shr rax, {neg_shift}
    mov r8, [rdi + {neg_at}]
    cmp [r8 + rax*8], rcx
    je .Lconv_no
    # a step
    mov rcx, [rdi + {steps}]
    inc rcx
    mov [rdi + {steps}], rcx
    mov r8, [rdi + {left}]
    dec r8
    mov [rdi + {left}], r8
    js .Lconv_over
    lea rax, [rcx + r8]
    mov [rbp - 32], rax
    # were the arguments compared in vain before?
    shl rsi, 32
    or rsi, rdx
    imul r11, rsi
    shr r11, {fp_shift}
    rorx rsi, rsi, 32
    mov rax, [rdi + {fp_at}]
    cmp [rax + r11*8], rsi
    je .Lconv_tried
    # the budget: none, or so many steps for a definition
    cmp byte ptr [r10 + {i_kind}], {k_def}
    jne 1f
    mov eax, [r10 + {i_height}]
    dec eax
    mov edx, {b_def}
    mov esi, {b_abbrev}
    cmp eax, -2
    cmovae edx, esi
    cmp rdx, r8
    cmovl r8, rdx
    mov [rdi + {left}], r8
1:  mov qword ptr [rbp - 40], 0
    mov rax, [r10 + {i_pmask}]
    test rax, rax
    jnz .Lconv_masked
    movabs r11, {memos}
    # ---- the arguments, the first one first
.Lconv_next:
    pop rdx
    test edx, edx
    jz .Lconv_all
    pop rsi
.Lconv_pair:
    mov esi, [r9 + rsi*8 + 12]
    mov edx, [r9 + rdx*8 + 12]
    mov ecx, esi
1:  mov eax, [r11 + rcx*4 + {o_uf}]
    test eax, eax
    jnz 3f
    mov r8d, edx
2:  mov eax, [r11 + r8*4 + {o_uf}]
    test eax, eax
    jnz 4f
    cmp ecx, r8d
    je .Lconv_same
    call {again}
    mov rdi, [rbp - 8]
    test eax, eax
    jz .Lconv_rest
    movabs r9, {nodes}
    movabs r11, {memos}
.Lconv_same:
    cmp qword ptr [rbp - 40], 0
    je .Lconv_next
    jmp .Lconv_mnext
3:  mov ecx, eax
    jmp 1b
4:  mov r8d, eax
    jmp 2b
.Lconv_all:
    mov rax, [rbp - 32]
    sub rax, [rdi + {steps}]
    mov [rdi + {left}], rax
    cmp byte ptr [rdi + {over}], 0
    jne .Lconv_dry
    mov ecx, [rbp - 12]
    mov edx, [rbp - 20]
1:  mov eax, [r11 + rcx*4 + {o_uf}]
    test eax, eax
    jnz 3f
2:  mov eax, [r11 + rdx*4 + {o_uf}]
    test eax, eax
    jnz 4f
    cmp ecx, edx
    je 6f
    jb 5f
    mov [r11 + rcx*4 + {o_uf}], edx
    mov eax, 1
    leave
    ret
5:  mov [r11 + rdx*4 + {o_uf}], ecx
6:  mov eax, 1
    leave
    ret
3:  mov ecx, eax
    jmp 1b
4:  mov edx, eax
    jmp 2b
    # ---- the classes of rax and r10
.Lconv_find:
1:  mov edi, [r11 + rax*4 + {o_uf}]
    test edi, edi
    jz 2f
    mov eax, edi
    jmp 1b
2:  mov edi, [r11 + r10*4 + {o_uf}]
    test edi, edi
    jz 3f
    mov r10d, edi
    jmp 2b
3:  cmp eax, r10d
    jne .Lconv_keep
    jmp .Lconv_down
    # ---- one class at each argument: x and y are still roots
.Lconv_one:
    cmp ecx, r8d
    jb 1f
    mov [r11 + rcx*4 + {o_uf}], r8d
    mov eax, 1
    leave
    ret
1:  mov [r11 + r8*4 + {o_uf}], ecx
    mov eax, 1
    leave
    ret
    # ---- proofs of one proposition where all others are equal, if the constant has no fewer places than there are arguments
.Lconv_masked:
    movabs r11, {memos}
    mov edx, [rbp - 16]
    movzx edx, byte ptr [r9 + rdx*8 + {o_nargs}]
    cmp dx, [r10 + {i_arity}]
    ja .Lconv_next
    mov [rbp - 40], rax
.Lconv_mnext:
    pop rdx
    test edx, edx
    jz .Lconv_all
    pop rsi
    movzx eax, byte ptr [r9 + rsi*8 + {o_nargs}]
    dec eax
    bt [rbp - 40], rax
    jc .Lconv_mnext
    jmp .Lconv_pair
.Lconv_dry:
    mov eax, 1
.Lconv_rest:
    # [a, x] and [b, y] to a:b and x:y
    mov r8d, eax
.Lconv_rest2:
    mov esi, [rbp - 16]
    shl rsi, 32
    mov eax, [rbp - 24]
    or rsi, rax
    mov edx, [rbp - 12]
    shl rdx, 32
    mov eax, [rbp - 20]
    or rdx, rax
    mov rcx, [rbp - 32]
    lea rsp, [rbp - 48]
    call {rest}
    leave
    ret
.Lconv_tried:
    mov r8d, 2
    jmp .Lconv_rest2
.Lconv_over:
    mov byte ptr [rdi + {over}], 1
.Lconv_no:
    leave
.Lconv_no0:
    xor eax, eax
    ret
.Lconv_far:
    mov ecx, [rbp - 12]
    mov r8d, [rbp - 20]
    leave
    jmp {far}
",
    nodes = const BASE, memos = const MEMOS_AT, infos = const HEAP_END, app = const APP, con = const CONST, spine = const SPINE, k_def = const K_DEF, s_tele = const S_TELE, pmax = const PMAX,
    b_def = const crate::engine_conv::B_DEF, b_abbrev = const crate::engine_conv::B_ABBREV,
    o_tag = const offset_of!(Rec, tag), o_head = const offset_of!(Rec, head), o_cell = const offset_of!(Rec, cell), o_nargs = const offset_of!(Rec, nargs), o_uf = const offset_of!(Memo, uf),
    i_kind = const offset_of!(Info, kind), i_seen = const offset_of!(Info, seen), i_height = const offset_of!(Info, height), i_pmask = const offset_of!(Info, pmask), i_arity = const offset_of!(Info, arity),
    over = const offset_of!(Kernel, en.over), steps = const offset_of!(Kernel, en.steps), left = const offset_of!(Kernel, en.left), sp_min = const offset_of!(Kernel, en.sp_min), ptop = const offset_of!(Kernel, en.ptop),
    neg_shift = const 64 - NEGB, fp_shift = const 64 - FPB,
    neg_at = const offset_of!(Kernel, en.neg_at), fp_at = const offset_of!(Kernel, en.fp_at),
    far = sym crate::engine_far::conv_far, rest = sym conv_rest, again = sym conv_again,
);
const _: () = assert!(NU == 4 && std::mem::size_of::<Rec>() == 32 && std::mem::size_of::<Memo>() == 16 && std::mem::size_of::<Info>() == 64);
const _: () = assert!(offset_of!(Rec, a) == 8 && offset_of!(Rec, b) == 12 && offset_of!(Rec, nargs) == offset_of!(Rec, tag) + 2);
