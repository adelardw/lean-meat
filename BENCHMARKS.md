# Local comparison with bee-lean

The baseline is [bee-lean 1.0.0](https://github.com/ma4ypic4y/bee-lean/tree/f7d797550b83c3402fed4245b8bcfaade617c187). Both builds used rustc 1.99.1 on Linux x86-64-v3 with ADX and their bundled profiles. The host was ARM64. QEMU 10.0.13 linux-user with CPU max counted translated block instructions through the plugin in arena/counter.c. The counter adds the length of a block at entry. It can overcount a block that exits early. Hardware perf was unavailable. The measurements cover the checker executable on the export and exclude shell startup.

## Mathlib

The input SHA-256 was `69b9d2463f562f5aef126a74b64629fe55922370edccbbf00540c9c25a46c290`. Both versions accepted it twice.

| Run | bee-lean | lean-meat |
|---|---:|---:|
| 1 | 135,631,264,163 | 133,685,869,788 |
| 2 | 135,631,271,519 | 133,685,881,964 |

The reduction was 1.434% in both trials. The repeat used 10,329,984 KiB peak RSS for the baseline and 11,484,876 KiB for the fork including QEMU. Concurrent work and emulation make elapsed times unsuitable for a native speed comparison. These local counts give no official Arena ranking.

## Other exports and tradeoffs

Negative percentages indicate fewer guest instructions. The Mathlib row uses the second trial.

| Export | bee-lean | lean-meat | Change |
|---|---:|---:|---:|
| init-prelude | 68,483,242 | 67,379,208 | -1.61% |
| init | 6,402,820,000 | 6,289,322,568 | -1.77% |
| std | 11,116,269,679 | 10,954,374,555 | -1.46% |
| cslib | 43,630,251,627 | 42,942,278,280 | -1.58% |
| cedar | 14,309,015,550 | 14,003,132,505 | -2.14% |
| con-leche | 34,145,120,386 | 35,376,476,331 | +3.61% |
| reachability | 4,798,902,666 | 4,674,245,345 | -2.60% |
| navier-stokes-euler | 34,619,781,698 | 33,774,534,377 | -2.44% |
| mathlib | 135,631,271,519 | 133,685,881,964 | -1.43% |
| gf3-matrix-product | 4,882,365,580 | 9,473,226,264 | +94.03% |
| magma-list-pair-n21 | 10,791,307,332 | 11,597,334,747 | +7.47% |

## Verdict checks

* [Arena snapshot 45589cc9](https://github.com/leanprover/lean-kernel-arena/tree/45589cc9cf94e5714a95c1d96b04bc58a35e8c04) had 503 inputs. All input digests matched results.json. The checker gave 490 correct fixed answers, 12 permitted answers and one decline. There were no wrong answers. Local runs used QEMU without Arena's native time limits.
* The decline was bugs/bvar-index-overflow, which reaches the inherited depth limit. The 11 corner-cases agreed with the official Lean checker. In particular nested-nonuniform-param was rejected. The Arena assigns no correctness score to either-outcome tests.
* The additional bad-prelude/nat-lor-sampled input from 0fdb04b and an Init export whose final theorem value was replaced by its type were both rejected.
* All 719 inherited tests met their expected outcomes, including one allowed decline on a negative input.

The results/ directory contains upstream measurements for bee-lean only.
