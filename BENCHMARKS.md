# lean-meat 0.1.3

Local comparison with 0.1.2 (a29bebc) using the same Rust 1.99.1, x86-64-v3 with ADX, Lake profile and QEMU counter described below. The profile matched 482 of 531 functions with 28 mismatches. A refreshed profile reduced Mathlib instruction count slightly further but raised the total for the 54 perf inputs by 4.19% relative to 0.1.2.

| Metric | 0.1.2 | 0.1.3 | Change |
|---|---:|---:|---:|
| Mathlib guest instructions | 132,471,325,817 | 132,261,695,206 | −0.158% |
| Mathlib peak RSS under QEMU (KiB) | 11,484,248 | 11,394,236 | −0.784% |
| 54 perf inputs, guest instructions | 25,247,032,062 | 25,128,888,614 | −0.468% |
| All 505 inputs, guest instructions | 297,009,146,605 | 297,283,633,229 | +0.092% |

One Mathlib run per build. Emulated peak memory and overlapping timings cannot establish native memory savings or wall-clock speed. Individual instruction counts increased on navier-stokes-euler (+1.50%) and con-leche (+0.12%). The previous decline on bugs/bvar-index-overflow cost 9,755,999 instructions. Checking it to rejection takes 297,626,322. Across the other 504 inputs the total fell by 13,383,699 instructions.

All 505 inputs matched the snapshot hashes below. There were 228 correct rejections, 265 correct acceptances, 12 permitted answers and zero declines. All 39 unit tests and 16 deep binder cases passed. The valid prefix of the deep export passed and the damaged Init control was rejected.

# lean-meat 0.1.2

The 0.1.2 build at 80355c1 uses the same Rust 1.99.1 toolchain, Lake profile and QEMU guest instruction counter as the 0.1.1 measurements below. The profile matched 507 of 528 functions, with 10 mismatches. One local Mathlib run used 132,471,325,817 guest instructions, down 0.27% from 0.1.1 and 2.33% from bee-lean. Peak RSS under emulation was 11,484,248 KiB. Native speed was not measured.

All 505 inputs matched the SHA-256 digests in [Arena snapshot a494a54c](https://github.com/leanprover/lean-kernel-arena/tree/a494a54c366213c1e6d23bcf1b019c98fcdd880d). The checker gave 492 correct fixed answers and 12 permitted answers, declining bugs/bvar-index-overflow because of the binder depth limit. The previous false rejection on other/nat-pow-base-zero-one is fixed. Both negative power tests and a damaged Init export were rejected. All 39 unit tests passed.

## Previous local benchmark for 0.1.1

All three executables ran on the same inputs with the same QEMU 10.0.13 linux-user guest instruction counter. The builds used rustc 1.99.1 and x86-64-v3 with ADX. The host was ARM64. The baseline uses bee-lean f7d7975, the published fork uses edcebcf and the candidate includes the changes up to f847989. Counted blocks may overcount instructions on early exits. The timings of overlapping emulated runs are unsuitable for native speed claims. There are no official scores for this candidate.

| Input | bee-lean | Published | Candidate | vs bee-lean | vs published |
|---|---:|---:|---:|---:|---:|
| cedar | 14,309,015,550 | 14,003,132,505 | 13,918,754,887 | -2.727% | -0.603% |
| con-leche | 34,145,120,386 | 35,376,476,331 | 24,859,646,398 | -27.194% | -29.728% |
| cslib | 43,630,251,627 | 42,942,278,280 | 42,885,123,434 | -1.708% | -0.133% |
| init | 6,402,820,000 | 6,289,322,568 | 6,290,587,340 | -1.753% | +0.020% |
| init-prelude | 68,483,242 | 67,375,587 | 67,214,392 | -1.853% | -0.239% |
| mathlib | 135,631,271,519 | 133,685,869,788 | 132,829,229,673 | -2.066% | -0.641% |
| navier-stokes-euler | 34,619,781,698 | 33,774,534,377 | 33,720,727,371 | -2.597% | -0.159% |
| perf/gf3-matrix-product | 4,882,365,580 | 9,473,226,264 | 3,305,736,667 | -32.292% | -65.104% |
| perf/magma-list-pair-n21 | 10,791,307,332 | 11,597,334,747 | 9,008,610,876 | -16.520% | -22.322% |
| reachability | 4,798,902,666 | 4,674,245,345 | 4,678,690,837 | -2.505% | +0.095% |
| std | 11,116,269,679 | 10,954,374,555 | 10,954,279,150 | -1.457% | -0.001% |
| Sum of 54 perf inputs | 29,619,493,715 | 34,680,786,845 | 25,896,421,278 | -12.570% | -25.329% |

The sum gives more weight to larger workloads. It is not the Arena ranking metric. The two example perf inputs are included in this sum. The historical numbers under results/ belong to the upstream checker.

## Validation

* 503 input SHA-256 digests matched the Arena snapshot at 45589cc9. There were 490 correct fixed answers, 12 permitted answers and the inherited decline on bugs/bvar-index-overflow. All verdicts matched the published fork.
* The extra negative case bad-prelude/nat-lor-sampled and the Init export with an invalid final proof were rejected.
* Verdicts also matched on 719 repository tests and an earlier 480-input small set. These overlap with the Arena run.
* All 37 unit tests passed, including a forced digest collision and vector operations against scalar reference results for operands spanning zero to 65 limbs.
* The profile was collected on the Lake 4.36 export at intermediate commit f09b158. Later changes retain that profile. The release build reported 511 of 528 functions matched and 7 mismatches. Rebuilding the profile on a different tree can change the measurements.

Run the unit tests on an x86-64-v3 ADX Linux host with Python 3 installed.

```sh
mkdir -p target
rustc --edition 2021 --test -O -C target-cpu=x86-64-v3 -C relocation-model=static src/main.rs -o target/checks
target/checks --test-threads=1
```
