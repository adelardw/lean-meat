//! Engine: every pair of nodes that `lke_conv` (`engine_same.rs`) does not answer, in machine code. `e_conv_far` of
//! `engine_conv.rs` with `e_conv_first`, `e_side_of` and `e_conv_loop` is the plain way beside it: the same rules in the
//! same order. Here are the ways taken often; whatever is rare is a call of Rust, which says 0 (go on), 1 (different) or
//! 2 (equal). The test builds ask the plain way after it and compare (`far_judge`).
//!
//! `lke_far`: a and b in the classes x and y, which differ. `lke_far_tried`: the same behind the arguments of the two
//! spines, which were compared in vain.
//!
//! What makes the answer right:
//!  1. "Different" comes from four places only: `neg` for this very pair of classes, Rust (1), the end of the rules
//!     (`e_stuck`), and a limit (`over`). With `over` nobody writes anything (condition 43): both ends ask it.
//!  2. A yes is one node or one class on both sides, or Rust's. `neg` and the classes are written at the two ends only.
//!  3. The look at a side (`la`, `lb`) belongs to the node beside it: it is made anew wherever that node changes. Low half:
//!     what `KINDS` or `TAGS` says of the head, then `op`, `flags`, `seen` of its constant; high half: the height. What is
//!     no constant has zeros there. The byte `op` is asked of a definition only.
//!  4. The same constant has the same height, so the names need a look only where the heights agree.
//!  5. The answers read in place are those the plain way reads first: `Memo::core` where the head may move, `Memo::whnf` for
//!     a definition, the entry of `sc` with its whole key. 0 stands for "not known" and goes to Rust.
//!  6. A form that the other side has left behind (R8): all pairs passed since the start, at most eight, by class.
//!  7. Every round is a step (`e_tick`); the stack and the pool are asked once at the entry (`e_deep`), as before. A frame
//!     here is 144 bytes.
//!  8. Native operations go to the plain loop, which takes over with all that is known (`far_on`).
use crate::engine::*;
use crate::engine_conv::{Look, KINDS, TAGS, L_CON, L_DEF, L_MOVES, L_NOPR, L_QUICK, L_RIGID, L_SHOWS};
use crate::heap::*;
use crate::info::*;
use crate::kernel::*;
use std::mem::offset_of;

extern "C" {
    // whole words: nobody promises the upper half of a u32
    pub(crate) fn lke_far(k: *mut Kernel, a: u64, b: u64, x: u64, y: u64) -> u32;
    fn lke_far_tried(k: *mut Kernel, a: u64, b: u64, x: u64, y: u64) -> u32;
}
/// What the machine code calls for "neither `lke_conv` nor a memo knows": itself, or with the judge around it.
#[cfg(not(any(audit, shadow)))]
pub(crate) use lke_far as conv_far;
#[cfg(any(audit, shadow))]
#[inline(never)]
pub(crate) extern "C" fn conv_far(k: *mut Kernel, a: u32, b: u32, x: u32, y: u32) -> u32 {
    let k = the_kernel(k);
    let r = unsafe { lke_far(k, a as u64, b as u64, x as u64, y as u64) };
    k.far_judge(a, b, x, y, false, r != 0);
    r
}

fn say(r: Option<bool>) -> u32 {
    match r {
        None => 0,
        Some(false) => 1,
        Some(true) => 2,
    }
}
#[inline(never)]
extern "C" fn far_deep(k: *mut Kernel) {
    let k = the_kernel(k);
    k.e_deep()
}
#[inline(never)]
extern "C" fn far_quick(k: *mut Kernel, a: u32, b: u32) -> u32 {
    let k = the_kernel(k);
    say(k.e_quick(a, b))
}
#[inline(never)]
extern "C" fn far_closed(k: *mut Kernel, a: u32, b: u32) -> u32 {
    let k = the_kernel(k);
    say(k.e_conv_numbers(a, b))
}
/// Spines of one constant.
#[inline(never)]
extern "C" fn far_args(k: *mut Kernel, a: u32, b: u32) -> u32 {
    let k = the_kernel(k);
    let (x, y) = (nd(nd(a).head), nd(nd(b).head));
    let n = nargs(a);
    if n != nargs(b) || !k.e_levels_eq(x.b, y.b) {
        return 0;
    }
    if n == 0 {
        return 2;
    }
    say(k.e_probe(a, b, n, x.a))
}
/// Rule 4: 0, a is no proof.
#[inline(never)]
extern "C" fn far_proof(k: *mut Kernel, a: u32, b: u32) -> u32 {
    let k = the_kernel(k);
    let la = k.e_side_of(a);
    if !k.e_is_proof_look(a, &la) {
        return 0;
    }
    let (t, u) = (k.e_type(a), k.e_type(b));
    1 + (!k.en.over && k.e_conv(t, u)) as u32
}
#[inline(never)]
extern "C" fn far_core(k: *mut Kernel, n: u32) -> u32 {
    let k = the_kernel(k);
    k.e_core(n)
}
#[inline(never)]
extern "C" fn far_whnf(k: *mut Kernel, n: u32) -> u32 {
    let k = the_kernel(k);
    k.e_whnf(n)
}
#[inline(never)]
extern "C" fn far_step(k: *mut Kernel, n: u32, floor: u32, at: *mut u32) -> u32 {
    let k = the_kernel(k);
    k.e_step_conv_at(n, floor, at)
}
#[inline(never)]
extern "C" fn far_cancel(k: *mut Kernel, a: u32, b: u32) -> u32 {
    let k = the_kernel(k);
    say(k.e_cancel_round(a, b))
}
#[inline(never)]
extern "C" fn far_stuck(k: *mut Kernel, a: u32, b: u32) -> u32 {
    let k = the_kernel(k);
    1 + k.e_stuck(a, b) as u32
}
/// The plain loop goes on in the middle of a round: the step is counted, nothing moves, the arguments were asked.
#[inline(never)]
extern "C" fn far_on(k: *mut Kernel, a: u32, b: u32, past: &[(u32, u32); 8], np: u32) -> u32 {
    let k = the_kernel(k);
    let (la, lb): (Look, Look) = (k.e_side_of(a), k.e_side_of(b));
    1 + k.e_conv_rounds(a, b, la, lb, true, *past, np as usize, true) as u32
}

/// Audit and shadow build: called behind every look at a side.
#[cfg(any(audit, shadow))]
#[inline(never)]
extern "C" fn far_look(k: *mut Kernel, n: u32, look: u64) {
    let k = the_kernel(k);
    k.judge_machine_look(n, look)
}
#[cfg(not(any(audit, shadow)))]
use far_deep as far_look;
const JUDGE: u32 = cfg!(any(audit, shadow)) as u32;

#[cfg(any(audit, shadow))]
thread_local! { static AGAIN: std::cell::Cell<bool> = const { std::cell::Cell::new(false) } }

impl Kernel {
    /// `e_conv_far` behind the arguments, by machine code.
    #[inline(always)]
    pub(crate) fn e_conv_tried(&mut self, a: u32, b: u32, x: u32, y: u32) -> bool {
        #[cfg(audit)]
        if crate::engine_audit::MADE_UP.get() {
            return self.e_conv_far(a, b, x, y, true);
        }
        let r = unsafe { lke_far_tried(self, a as u64, b as u64, x as u64, y as u64) } != 0;
        #[cfg(any(audit, shadow))]
        self.far_judge(a, b, x, y, true, r);
        r
    }
    /// Audit and shadow build: the plain way is asked the same question and must say the same. Its own questions go
    /// through the machine code and are not judged again; most find a memo.
    #[cfg(any(audit, shadow))]
    #[inline(never)]
    fn far_judge(&mut self, a: u32, b: u32, x: u32, y: u32, tried: bool, r: bool) {
        #[cfg(audit)]
        if !asks!(self) {
            return;
        }
        if self.en.over || AGAIN.get() {
            return;
        }
        AGAIN.set(true);
        let (left, steps) = (self.en.left, self.en.steps);
        self.en.left = i64::MAX / 2;
        let (p, q) = if x < y { (x, y) } else { (y, x) };
        let key = (p as u64) << 32 | q as u64;
        let s = (key.wrapping_mul(0x9E3779B97F4A7C15) >> (64 - NEGB)) as usize;
        if self.en.neg[s] == key {
            self.en.neg[s] = 0
        }
        let w = self.e_conv_far(a, b, x, y, tried);
        AGAIN.set(false);
        if self.en.over || w != r {
            limit("AUDIT: the machine code and the plain way give two answers to one question")
        }
        self.en.left = left;
        self.en.steps = steps
    }
}

std::arch::global_asm!(r#"
# rbx: a, rbp: b, r13: la, r14: lb, r12: the kernel, r15: nodes; r8: the engine's memos, whenever no Rust ran since; the rest is free
# frame: 0 the pairs passed (eight), 64 how many, 68 were the arguments tried, 72 the pair of classes, 80 something has moved
.equ F_NP, 64
.equ F_TRIED, 68
.equ F_KEY, 72
.equ F_MOVED, 80
.equ F_SIZE, 88
.macro LFAR_RUST f
    mov rdi, r12
    call \f
    movabs r8, {memos}
.endm
# after a call that may have hit a limit
.macro LFAR_OVER
    cmp byte ptr [r12 + {over}], 0
    jne .Lfar_out
.endm
# the look at node \n: rax, rcx, rdx
.macro LFAR_LOOK d w b n side
    mov ecx, [r15 + \n*8 + {o_head}]
    cmp byte ptr [r15 + rcx*8 + {o_tag}], {con}
    jne .Lother\@
    mov ecx, [r15 + rcx*8 + 8]
    shl rcx, 6
    movabs rdx, {infos}
    mov \w, [rdx + rcx]
    mov eax, [rdx + rcx + {i_height}]
    movzx edx, \b
    mov \b, [rdx + .Lfar_kinds]
    shl rax, 32
    or \d, rax
    test \w, {i_show} << 16
    jz .Llooked\@
    call .Lfar_show_\side
    jmp .Llooked\@
.Lother\@:
    call .Lfar_other_\side
.Llooked\@:
.if {judge}
    push rcx
    push rcx
    mov rdi, r12
    mov rsi, \n
    mov rdx, \d
    call {look}
    movabs r8, {memos}
    pop rcx
    pop rcx
.endif
.endm
# no constant at the head (its node is rcx)
.macro LFAR_OTHER d w b n side
.Lfar_other_\side:
    movzx edx, byte ptr [r15 + \n*8 + {o_tag}]
    xor ecx, ecx
    cmp edx, {app}
    je 2f
    movzx \w, byte ptr [rdx + .Lfar_tags]
    cmp edx, {cell}
    jne 1f
    cmp dword ptr [r15 + \n*8 + {o_c}], 0
    je 1f
3:  mov \w, {l_moves}
1:  ret
2:  mov ecx, [r15 + \n*8 + {o_head}]
    cmp byte ptr [r15 + rcx*8 + {o_tag}], {cell}
    jne 3b
    cmp dword ptr [r15 + rcx*8 + {o_c}], 0
    jne 3b
    mov \w, {l_rigid}
    ret
# a successor, or a sum with a number: rcx is 64 * the name and stays
.Lfar_show_\side:
    movzx eax, byte ptr [r15 + \n*8 + {o_nargs}]
    mov edx, ecx
    shr edx, 6
    cmp eax, 1
    jne 1f
    cmp edx, [r12 + {succ}]
    je 2f
1:  cmp eax, 2
    jne 3f
    cmp edx, [r12 + {add}]
    jne 3f
    mov eax, [r15 + \n*8 + 12]
    cmp byte ptr [r15 + rax*8 + {o_tag}], {nat}
    jne 3f
2:  or \d, {l_shows}
3:  ret
.endm
# one unfolding of \n above the floor rcx: the node in eax. The slot of sc that missed is handed to far_step (rcx).
.macro LFAR_STEP n n32
    imul eax, \n32, {mul1}
    imul edx, ecx, {mul2}
    xor eax, edx
    shr eax, {sc_shift}
    lea eax, [rax + rax*2]
    mov rdx, [r12 + {sc_at}]
    shl rcx, 32
    or rcx, \n
    cmp [rdx + rax*4], rcx
    jne .Lstep\@
    mov eax, [rdx + rax*4 + 8]
.Lstepped\@:
    .pushsection .text.lke_far_cold, "ax", @progbits
.Lstep\@:
    xchg rcx, rdx
    lea rcx, [rcx + rax*4]
    shr rdx, 32
    mov esi, \n32
    LFAR_RUST {step}
    LFAR_OVER
    jmp .Lstepped\@
    .popsection
.endm
# the same with every height below it
.macro LFAR_STEPALL n n32
    imul eax, \n32, {mul1}
    xor eax, {mul2_all}
    shr eax, {sc_shift}
    lea eax, [rax + rax*2]
    mov rdx, [r12 + {sc_at}]
    cmp [rdx + rax*4], \n32
    jne .Lstep\@
    cmp dword ptr [rdx + rax*4 + 4], -1
    jne .Lstep\@
    mov eax, [rdx + rax*4 + 8]
.Lstepped\@:
    .pushsection .text.lke_far_cold, "ax", @progbits
.Lstep\@:
    lea rcx, [rdx + rax*4]
    mov edx, -1
    mov esi, \n32
    LFAR_RUST {step}
    LFAR_OVER
    jmp .Lstepped\@
    .popsection
.endm
# the classes of a and b to esi and edi; one class: equal
.macro LFAR_CLASSES
    mov esi, ebx
    mov edi, ebp
    mov eax, [r8 + rbx*4 + {o_uf}]
    or eax, [r8 + rbp*4 + {o_uf}]
    jnz .Lfind\@
.Lfound\@:
    cmp esi, edi
    je .Lfar_yes
    .pushsection .text.lke_far_cold, "ax", @progbits
.Lfind\@:
    call .Lfar_roots
    jmp .Lfound\@
    .popsection
.endm
# both sides are of the kinds that `e_quick` knows
.macro LFAR_QUICK
    mov eax, r13d
    and eax, r14d
    test al, {l_quick}
    jz .Lslow\@
    mov esi, ebx
    mov edx, ebp
    LFAR_RUST {quick}
    test eax, eax
    jnz .Lfar_said
    LFAR_OVER
.Lslow\@:
.endm
.macro LFAR_ENTRY
    push rbx
    push rbp
    push r12
    push r13
    push r14
    push r15
    sub rsp, F_SIZE
    mov r12, rdi
    mov ebx, esi
    mov ebp, edx
    movabs r15, {nodes}
    movabs r8, {memos}
    # the pair of classes, the smaller one in the high half
    shl rcx, 32
    or rcx, r9
    rorx rax, rcx, 32
    cmp rcx, rax
    cmova rcx, rax
    mov [rsp + F_KEY], rcx
.endm

# behind the look at a: a constant whose spines are no proofs, with no more arguments than its type shows
.macro LFAR_NOPROOF
    test r13d, {s_noprop} << 24
    jz .Lmay\@
    movabs rdx, {infos}
    movzx eax, byte ptr [r15 + rbx*8 + {o_nargs}]
    cmp ax, [rdx + rcx + {i_arity}]
    ja .Lmay\@
    or r13, {l_nopr}
.Lmay\@:
.endm
    .globl lke_far
    .p2align 6
lke_far:
    mov r9d, r8d
    LFAR_ENTRY
    cmp rsp, [r12 + {sp_min}]
    jb .Lfar_deep
    cmp dword ptr [r12 + {ptop}], {pmax}
    ja .Lfar_deep
    movzx eax, byte ptr [r15 + rbx*8 + {o_tag}]
    mov edx, {quick_tags}
    bt edx, eax
    jc .Lfar_quick0
.Lfar_open:
    # known to be different?
    movabs rax, 0x9E3779B97F4A7C15
    imul rax, rcx
    shr rax, {neg_shift}
    mov rdx, [r12 + {neg_at}]
    cmp [rdx + rax*8], rcx
    je .Lfar_out
    inc qword ptr [r12 + {steps}]
    dec qword ptr [r12 + {left}]
    js .Lfar_limit
    LFAR_LOOK r13, r13d, r13b, rbx, a
    LFAR_NOPROOF
    LFAR_LOOK r14, r14d, r14b, rbp, b
    # two closed definitions: numbers are computed
    movzx eax, word ptr [r15 + rbx*8 + {o_cell}]
    or ax, [r15 + rbp*8 + {o_cell}]
    jz .Lfar_closed
.Lfar_notclosed:
    # spines of one constant: the arguments first
    mov rax, r13
    xor rax, r14
    test rax, {l_same}
    jz .Lfar_args0
.Lfar_differ:
    movzx ecx, byte ptr [r15 + rbx*8 + {o_nargs}]
.Lfar_start:
    test r13d, {l_nopr}
    jz .Lfar_proof
.Lfar_noproof:
    vpxor xmm0, xmm0, xmm0
    vmovdqu [rsp], ymm0
    vmovdqu [rsp + 32], ymm0
    mov [rsp], ebx
    mov [rsp + 4], ebp
    mov dword ptr [rsp + F_NP], 1
    mov [rsp + F_TRIED], ecx
    jmp .Lfar_round

    # ---- a or b is new, and so is its look
    .p2align 4
.Lfar_moved:
    LFAR_CLASSES
    mov eax, r13d
    and eax, r14d
    test al, {l_quick}
    jnz .Lfar_quick1
.Lfar_past:
    # has one side landed on a form that the other has left behind?
    mov eax, [rsp + F_NP]
    cmp eax, 1
    jne .Lfar_many
    mov ecx, [rsp]
    mov edx, [rsp + 4]
    cmp ecx, edi
    je .Lfar_yes
    cmp edx, esi
    je .Lfar_yes
    mov ecx, [r8 + rcx*4 + {o_uf}]
    or ecx, [r8 + rdx*4 + {o_uf}]
    jnz .Lfar_each
    mov [rsp + 8], ebx
    mov [rsp + 12], ebp
    mov qword ptr [rsp + F_NP], 2
    # ---- a round
.Lfar_round:
    inc qword ptr [r12 + {steps}]
    dec qword ptr [r12 + {left}]
    js .Lfar_limit
    mov eax, r13d
    or eax, r14d
    test al, {l_moves} | {l_shows}
    jnz .Lfar_moves
.Lfar_defs:
    # eax: la | lb
    mov ecx, r13d
    and ecx, r14d
    test cl, {l_def}
    jz .Lfar_one
    test eax, 0xff00
    jnz .Lfar_ops
    mov rcx, r14
    shr rcx, 32
    mov rdx, r13
    shr rdx, 32
    cmp edx, ecx
    je .Lfar_level
    jb 1f
    # a stands higher: it is opened down to the height of b
    LFAR_STEP rbx, ebx
    cmp eax, ebx
    je .Lfar_stuck
    mov ebx, eax
    LFAR_LOOK r13, r13d, r13b, rbx, a
    jmp .Lfar_moved
1:  mov ecx, edx
    LFAR_STEP rbp, ebp
    cmp eax, ebp
    je .Lfar_stuck
    mov ebp, eax
    LFAR_LOOK r14, r14d, r14b, rbp, b
    jmp .Lfar_moved
.Lfar_level:
    # one height: one constant?
    cmp dword ptr [rsp + F_TRIED], 0
    jne .Lfar_both
    mov eax, [r15 + rbx*8 + {o_head}]
    mov ecx, [r15 + rbp*8 + {o_head}]
    mov eax, [r15 + rax*8 + 8]
    cmp eax, [r15 + rcx*8 + 8]
    je .Lfar_args1
.Lfar_both:
    LFAR_STEPALL rbx, ebx
    cmp eax, ebx
    je 1f
    mov ebx, eax
    LFAR_LOOK r13, r13d, r13b, rbx, a
    LFAR_STEPALL rbp, ebp
    cmp eax, ebp
    je .Lfar_moved
    mov ebp, eax
    LFAR_LOOK r14, r14d, r14b, rbp, b
    jmp .Lfar_moved
1:  LFAR_STEPALL rbp, ebp
    cmp eax, ebp
    je .Lfar_stuck
    mov ebp, eax
    LFAR_LOOK r14, r14d, r14b, rbp, b
    jmp .Lfar_moved

    # ---- not two definitions
    .p2align 4
.Lfar_one:
    test al, {l_def}
    jz .Lfar_stuck
    test r13b, {l_def}
    jz 2f
    test r14b, {l_rigid}
    jnz 1f
    test r13d, 0xff00
    jnz .Lfar_on
    LFAR_STEPALL rbx, ebx
    cmp eax, ebx
    je .Lfar_stuck
    mov ebx, eax
    LFAR_LOOK r13, r13d, r13b, rbx, a
    jmp .Lfar_moved
1:  # the other side never moves: a goes as far as it can
    mov eax, [r8 + rbx*4 + {o_whnf}]
    test eax, eax
    jz .Lfar_whnf_a
.Lfar_whnfed_a:
    cmp eax, ebx
    je .Lfar_stuck
    mov ebx, eax
    mov dword ptr [rsp + F_TRIED], 0
    LFAR_CLASSES
    LFAR_LOOK r13, r13d, r13b, rbx, a
    LFAR_QUICK
    test r13b, {l_def}
    jnz .Lfar_stuck
    jmp .Lfar_round
2:  test r13b, {l_rigid}
    jnz 1f
    test r14d, 0xff00
    jnz .Lfar_on
    LFAR_STEPALL rbp, ebp
    cmp eax, ebp
    je .Lfar_stuck
    mov ebp, eax
    LFAR_LOOK r14, r14d, r14b, rbp, b
    jmp .Lfar_moved
1:  mov eax, [r8 + rbp*4 + {o_whnf}]
    test eax, eax
    jz .Lfar_whnf_b
.Lfar_whnfed_b:
    cmp eax, ebp
    je .Lfar_stuck
    mov ebp, eax
    mov dword ptr [rsp + F_TRIED], 0
    LFAR_CLASSES
    LFAR_LOOK r14, r14d, r14b, rbp, b
    LFAR_QUICK
    test r14b, {l_def}
    jnz .Lfar_stuck
    jmp .Lfar_round

    # ---- a side whose head may move without an unfolding, or a number with successors
    .p2align 4
.Lfar_moves:
    cmp byte ptr [r15 + rbx*8 + {o_tag}], {proj}
    je .Lfar_proj
.Lfar_cores:
    mov dword ptr [rsp + F_MOVED], 0
    test r13b, {l_moves}
    jz 1f
    mov eax, [r8 + rbx*4 + {o_core}]
    test eax, eax
    jz .Lfar_core_a
.Lfar_cored_a:
    cmp eax, ebx
    je 1f
    mov ebx, eax
    mov dword ptr [rsp + F_MOVED], 1
1:  test r14b, {l_moves}
    jz 1f
    mov eax, [r8 + rbp*4 + {o_core}]
    test eax, eax
    jz .Lfar_core_b
.Lfar_cored_b:
    cmp eax, ebp
    je 1f
    mov ebp, eax
    mov dword ptr [rsp + F_MOVED], 1
1:  cmp dword ptr [rsp + F_MOVED], 0
    je .Lfar_unmoved
    mov dword ptr [rsp + F_TRIED], 0
    LFAR_CLASSES
    LFAR_LOOK r13, r13d, r13b, rbx, a
    LFAR_LOOK r14, r14d, r14b, rbp, b
    LFAR_QUICK
.Lfar_unmoved:
    mov eax, r13d
    and eax, r14d
    test al, {l_shows}
    jnz .Lfar_cancel
.Lfar_uncancelled:
    mov eax, r13d
    or eax, r14d
    jmp .Lfar_defs

    # ---- the ends
.Lfar_stuck:
    mov esi, ebx
    mov edx, ebp
    LFAR_RUST {stuck}
.Lfar_said:
    # 1: different, 2: equal
    cmp eax, 1
    je .Lfar_no
.Lfar_yes:
    cmp byte ptr [r12 + {over}], 0
    jne .Lfar_out
    mov ecx, [rsp + F_KEY]
    mov edx, [rsp + F_KEY + 4]
1:  mov eax, [r8 + rcx*4 + {o_uf}]
    test eax, eax
    jnz 3f
2:  mov eax, [r8 + rdx*4 + {o_uf}]
    test eax, eax
    jnz 4f
    mov eax, 1
    cmp ecx, edx
    je .Lfar_ret
    jb 5f
    mov [r8 + rcx*4 + {o_uf}], edx
    jmp .Lfar_ret
5:  mov [r8 + rdx*4 + {o_uf}], ecx
.Lfar_ret:
    add rsp, F_SIZE
    pop r15
    pop r14
    pop r13
    pop r12
    pop rbp
    pop rbx
    ret
3:  mov ecx, eax
    jmp 1b
4:  mov edx, eax
    jmp 2b
.Lfar_no:
    cmp byte ptr [r12 + {over}], 0
    jne .Lfar_out
    mov rcx, [rsp + F_KEY]
    movabs rax, 0x9E3779B97F4A7C15
    imul rax, rcx
    shr rax, {neg_shift}
    mov rdx, [r12 + {neg_at}]
    mov [rdx + rax*8], rcx
.Lfar_out:
    xor eax, eax
    jmp .Lfar_ret

    # ---- more than one pair passed: four at a time, forms against forms and nobody in a class
    .p2align 4
.Lfar_many:
    vmovd xmm2, edi
    vpinsrd xmm2, xmm2, esi, 1
    vpbroadcastq ymm2, xmm2
    movabs r9, {memos_hi}
    vpcmpeqd ymm3, ymm2, [rsp]
    vmovdqa ymm6, [.Lfar_signs]
    vpxor ymm0, ymm6, [rsp]
    vpcmpeqd ymm5, ymm5, ymm5
    vpgatherdd ymm4, [r9 + ymm0*4], ymm5
    vpor ymm3, ymm3, ymm4
    cmp eax, 4
    ja 2f
1:  vptest ymm3, ymm3
    vzeroupper
    jnz .Lfar_each
    mov ecx, eax
    and ecx, 7
    mov [rsp + rcx*8], ebx
    mov [rsp + rcx*8 + 4], ebp
    inc eax
    mov [rsp + F_NP], eax
    jmp .Lfar_round
2:  vpcmpeqd ymm1, ymm2, [rsp + 32]
    vpor ymm3, ymm3, ymm1
    vpxor ymm0, ymm6, [rsp + 32]
    vpcmpeqd ymm5, ymm5, ymm5
    vpgatherdd ymm4, [r9 + ymm0*4], ymm5
    vpor ymm3, ymm3, ymm4
    jmp 1b

    .pushsection .text.lke_far_cold, "ax", @progbits
    LFAR_OTHER r13, r13d, r13b, rbx, a
    LFAR_OTHER r14, r14d, r14b, rbp, b
.Lfar_roots:
    # esi and edi to their classes: eax
1:  mov eax, [r8 + rsi*4 + {o_uf}]
    test eax, eax
    jz 2f
    mov esi, eax
    jmp 1b
2:  mov eax, [r8 + rdi*4 + {o_uf}]
    test eax, eax
    jz 3f
    mov edi, eax
    jmp 2b
3:  ret
    # one pair after the other, by class: the left form against b, the right one against a
.Lfar_each:
    xor r9d, r9d
1:  mov ecx, [rsp + r9*8]
    test ecx, ecx
    jz 5f
    mov edx, [rsp + r9*8 + 4]
2:  mov eax, [r8 + rcx*4 + {o_uf}]
    test eax, eax
    jz 3f
    mov ecx, eax
    jmp 2b
3:  mov eax, [r8 + rdx*4 + {o_uf}]
    test eax, eax
    jz 4f
    mov edx, eax
    jmp 3b
4:  cmp ecx, edi
    je .Lfar_yes
    cmp edx, esi
    je .Lfar_yes
    inc r9d
    cmp r9d, 8
    jne 1b
5:  mov eax, [rsp + F_NP]
    mov ecx, eax
    and ecx, 7
    mov [rsp + rcx*8], ebx
    mov [rsp + rcx*8 + 4], ebp
    inc eax
    mov [rsp + F_NP], rax
    jmp .Lfar_round
.Lfar_deep:
    LFAR_RUST {deep}
    ud2
.Lfar_quick0:
    movzx eax, byte ptr [r15 + rbp*8 + {o_tag}]
    bt edx, eax
    jnc .Lfar_open
    mov esi, ebx
    mov edx, ebp
    LFAR_RUST {quick}
    cmp eax, 1
    ja .Lfar_yes
    je .Lfar_out
    LFAR_OVER
    mov rcx, [rsp + F_KEY]
    jmp .Lfar_open
.Lfar_limit:
    mov byte ptr [r12 + {over}], 1
    jmp .Lfar_out
.Lfar_closed:
    mov eax, r13d
    and eax, r14d
    test al, {l_def}
    jz .Lfar_notclosed
    cmp dword ptr [r12 + {k_nat}], 0
    je .Lfar_notclosed
    mov esi, ebx
    mov edx, ebp
    LFAR_RUST {closed}
    test eax, eax
    jnz .Lfar_said
    LFAR_OVER
    jmp .Lfar_notclosed
    # the looks agree: is it one constant, with as many arguments?
.Lfar_args0:
    test r13b, {l_con}
    jz .Lfar_differ
    mov eax, [r15 + rbx*8 + {o_tag}]
    mov edx, [r15 + rbp*8 + {o_tag}]
    cmp al, {app}
    jne .Lfar_differ
    xor edx, eax
    test edx, 0x00FF00FF
    jnz .Lfar_differ
    mov eax, [r15 + rbx*8 + {o_head}]
    mov ecx, [r15 + rbp*8 + {o_head}]
    mov eax, [r15 + rax*8 + 8]
    cmp eax, [r15 + rcx*8 + 8]
    jne .Lfar_differ
    mov esi, ebx
    mov edx, ebp
    LFAR_RUST {args}
    test eax, eax
    jnz .Lfar_said
    LFAR_OVER
    jmp .Lfar_differ
.Lfar_args1:
    mov esi, ebx
    mov edx, ebp
    LFAR_RUST {args}
    test eax, eax
    jnz .Lfar_said
    LFAR_OVER
    jmp .Lfar_both
.Lfar_proof:
    mov esi, ebx
    mov edx, ebp
    LFAR_RUST {proof}
    test eax, eax
    jnz .Lfar_said
    LFAR_OVER
    movzx ecx, byte ptr [r15 + rbx*8 + {o_nargs}]
    jmp .Lfar_noproof
.Lfar_quick1:
    mov esi, ebx
    mov edx, ebp
    LFAR_RUST {quick}
    test eax, eax
    jnz .Lfar_said
    LFAR_OVER
    LFAR_CLASSES
    jmp .Lfar_past
.Lfar_whnf_a:
    mov esi, ebx
    LFAR_RUST {whnf}
    LFAR_OVER
    jmp .Lfar_whnfed_a
.Lfar_whnf_b:
    mov esi, ebp
    LFAR_RUST {whnf}
    LFAR_OVER
    jmp .Lfar_whnfed_b
.Lfar_core_a:
    mov esi, ebx
    LFAR_RUST {core}
    LFAR_OVER
    jmp .Lfar_cored_a
.Lfar_core_b:
    mov esi, ebp
    LFAR_RUST {core}
    LFAR_OVER
    jmp .Lfar_cored_b
.Lfar_proj:
    # one field of one structure, of terms in one class
    cmp byte ptr [r15 + rbp*8 + {o_tag}], {proj}
    jne .Lfar_cores
    mov rax, [r15 + rbx*8 + 8]
    cmp rax, [r15 + rbp*8 + 8]
    jne .Lfar_cores
    mov esi, [r15 + rbx*8 + {o_c}]
    mov edi, [r15 + rbp*8 + {o_c}]
    call .Lfar_roots
    cmp esi, edi
    je .Lfar_yes
    jmp .Lfar_cores
.Lfar_cancel:
    mov esi, ebx
    mov edx, ebp
    LFAR_RUST {cancel}
    test eax, eax
    jnz .Lfar_said
    LFAR_OVER
    jmp .Lfar_uncancelled
    # a definition with a native operation: one constant? then the plain loop
.Lfar_ops:
    cmp dword ptr [rsp + F_TRIED], 0
    jne .Lfar_on
    mov eax, [r15 + rbx*8 + {o_head}]
    mov ecx, [r15 + rbp*8 + {o_head}]
    mov eax, [r15 + rax*8 + 8]
    cmp eax, [r15 + rcx*8 + 8]
    jne .Lfar_on
    mov esi, ebx
    mov edx, ebp
    LFAR_RUST {args}
    test eax, eax
    jnz .Lfar_said
    LFAR_OVER
.Lfar_on:
    mov esi, ebx
    mov edx, ebp
    mov rcx, rsp
    mov r8d, [rsp + F_NP]
    LFAR_RUST {on}
    jmp .Lfar_said

    .globl lke_far_tried
    .p2align 4
lke_far_tried:
    mov r9d, r8d
    LFAR_ENTRY
    LFAR_LOOK r13, r13d, r13b, rbx, a
    LFAR_NOPROOF
    LFAR_LOOK r14, r14d, r14b, rbp, b
    jmp .Lfar_differ
    .popsection
    .pushsection .rodata.lke_far, "a", @progbits
    .p2align 5
.Lfar_signs:
    .fill 8, 4, 0x80000000
.Lfar_kinds:
    .byte {is0}, {is1}, {is2}, {is3}, {is4}, {is5}, {is6}, {is7}, {is8}
    .fill 247, 1, {l_con}
.Lfar_tags:
    .byte {t0}, {t1}, {t2}, {t3}, {t4}, {t5}, {t6}, {t7}, {t8}, {t9}, {t10}, {t11}, {t12}
    .fill 243, 1, 0
    .popsection
"#,
    nodes = const BASE, memos = const MEMOS_AT, memos_hi = const MEMOS_AT + offset_of!(Memo, uf) + (1usize << 33), infos = const HEAP_END,
    app = const APP, con = const CONST, cell = const CELL, proj = const PROJ, nat = const NAT, pmax = const PMAX,
    l_def = const L_DEF, l_rigid = const L_RIGID, l_moves = const L_MOVES, l_shows = const L_SHOWS, l_quick = const L_QUICK, l_con = const L_CON, l_nopr = const L_NOPR,
    l_same = const !(L_SHOWS as i32 | L_NOPR as i32), quick_tags = const crate::engine_conv::QUICK,
    i_show = const I_SHOW, s_noprop = const S_NOPROP,
    o_tag = const offset_of!(Rec, tag), o_head = const offset_of!(Rec, head), o_cell = const offset_of!(Rec, cell), o_nargs = const offset_of!(Rec, nargs), o_c = const offset_of!(Rec, c),
    o_uf = const offset_of!(Memo, uf), o_core = const offset_of!(Memo, core), o_whnf = const offset_of!(Memo, whnf),
    i_height = const offset_of!(Info, height), i_arity = const offset_of!(Info, arity),
    over = const offset_of!(Kernel, en.over), steps = const offset_of!(Kernel, en.steps), left = const offset_of!(Kernel, en.left), sp_min = const offset_of!(Kernel, en.sp_min), ptop = const offset_of!(Kernel, en.ptop),
    neg_shift = const 64 - NEGB, sc_shift = const 32 - SCB,
    neg_at = const offset_of!(Kernel, en.neg_at), sc_at = const offset_of!(Kernel, en.sc_at), succ = const offset_of!(Kernel, en.k.succ_name), add = const offset_of!(Kernel, en.k.add_name), k_nat = const offset_of!(Kernel, en.k.nat),
    mul1 = const 0x9E3779B1u32 as i32, mul2 = const 0x85EBCA77u32 as i32, mul2_all = const u32::MAX.wrapping_mul(0x85EBCA77) as i32,
    is0 = const KINDS[0], is1 = const KINDS[1], is2 = const KINDS[2], is3 = const KINDS[3], is4 = const KINDS[4], is5 = const KINDS[5], is6 = const KINDS[6], is7 = const KINDS[7], is8 = const KINDS[8],
    t0 = const TAGS[0], t1 = const TAGS[1], t2 = const TAGS[2], t3 = const TAGS[3], t4 = const TAGS[4], t5 = const TAGS[5], t6 = const TAGS[6], t7 = const TAGS[7], t8 = const TAGS[8], t9 = const TAGS[9], t10 = const TAGS[10], t11 = const TAGS[11], t12 = const TAGS[12],
    judge = const JUDGE, look = sym far_look,
    step = sym far_step, quick = sym far_quick, deep = sym far_deep, closed = sym far_closed, args = sym far_args, proof = sym far_proof, whnf = sym far_whnf, core = sym far_core, cancel = sym far_cancel, stuck = sym far_stuck, on = sym far_on,
);
const _: () = assert!(NU == 4 && std::mem::size_of::<Rec>() == 32 && std::mem::size_of::<Memo>() == 16 && std::mem::size_of::<Info>() == 64);
const _: () = assert!(offset_of!(Rec, a) == 8 && offset_of!(Rec, b) == 12 && offset_of!(Rec, nargs) == offset_of!(Rec, tag) + 2);
const _: () = assert!(offset_of!(Info, kind) == 0 && offset_of!(Info, op) == 1 && offset_of!(Info, flags) == 2 && offset_of!(Info, seen) == 3);
const _: () = assert!(offset_of!((u32, u32), 0) == 0 && offset_of!((u32, u32), 1) == 4);
