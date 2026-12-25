# lean-meat measurements

## Development build jet65

Local QEMU user-mode x86-64 runs on the same Mathlib export. Each row is a single run. Dividing the guest count by six billion yields a normalized time. Hardware counters, actual time and native peak memory may differ. These results have no official Arena status.

| Build | Guest instructions | Normalized seconds | Peak RSS including QEMU (GiB) |
| --- | ---: | ---: | ---: |
| [bee-lean 1.1.1](https://github.com/ma4ypic4y/bee-lean/tree/f3e7ba68015e963e8763ff8588c1ba03f7034f42) | 73,975,152,034 | 12.329 | 11.29 |
| Earlier local build Sprint | 69,404,448,299 | 11.567 | 14.06 |
| jet65 | 66,636,261,955 | 11.106 | 13.69 |

Relative to bee-lean 1.1.1, the instruction count fell 9.92% and peak RSS rose 21.18%. Relative to Sprint, Mathlib used 3.99% fewer instructions and the nine large inputs together used 1.74% fewer. Two inputs regressed relative to Sprint. The count rose 3.28% on con-leche and 0.78% on navier-stokes-euler. Sprint was also profiled by instruction address.

The [input manifest](bench/inputs.csv) records the digests and sizes from [this Arena revision](https://github.com/leanprover/lean-kernel-arena/tree/069cdffb343260b5642aeb11044f19b2123a25b5). The [results](results/jet65.csv) include all 514 verdicts and the counts for nine large inputs. The checker accepted 268 required accepts and rejected 234 required rejects. The other 12 allow either verdict. No run declined. Separately, the repository test harness permits a decline on negative inputs. The malformed fast-bad-text-pi-ie.ndjson fixture returned 2.

The release and a separate Lean 4.38.0-rc1 reference checker agreed with all 592 generated cases, split evenly between accepts and rejects. A diagnostic build repeated the entire conversion after the deferred checks succeeded, including 192,411 comparisons on Std. These checks do not prove soundness.

### Reproduction

Build with Rust 1.99.1 on Linux x86-64-v3 with ADX. The supplied profile matched 698 of 698 reported functions. To rebuild that profile in a new directory, place llvm-profdata on PATH and run `bash arena/train.sh /path/to/lake.ndjson target/lake-build` using the Lean 4.36.0 Lake export. The training script checks its digest and excludes every evaluation input.

Use Python 3.11 or newer. The first command below uses native perf and GNU time. The runner also supports --functional or QEMU with --qemu, --sysroot and --plugin using [the block counter](arena/counter.c). The runner verifies digests before each measurement series and invokes a fresh checker for each file.

```sh
python3 bench/run.py /path/to/exports --test mathlib --output measured.csv
python3 tests/congruence/frontier.py
python3 tests/congruence/check-cases.py comparisons.csv ./run
```

Omit --test mathlib to run the entire manifest. Choose a new output file for each run.

# lean-meat 0.1.4 candidate

The build at 0f198cb uses Rust 1.99.1 and the same profile and flags as 0.1.3 (afe884d). The profile matched 479 of 534 functions with 34 mismatches. Measurements used the QEMU guest counter described below.

## Mathlib

Two sequential pairs in opposite order on the same host. Elapsed time includes emulation. The difference in guest instruction counts is much smaller than the variation in wall time. Native speed and memory remain unverified.

| Run | Build | Guest instructions | QEMU seconds | Peak RSS (KiB) |
|---:|---|---:|---:|---:|
| 1 | 0.1.3 | 132,261,673,446 | 668.53 | 11,428,588 |
| 2 | 0.1.4 | 132,148,578,916 | 620.24 | 10,954,904 |
| 3 | 0.1.4 | 132,148,589,120 | 557.91 | 10,955,464 |
| 4 | 0.1.3 | 132,261,680,530 | 652.38 | 11,428,004 |

Mean guest instructions fell 0.086%, mean peak RSS fell 462 MiB (4.14%) and mean elapsed time fell 10.81%. Two pairs do not establish the size of a native speedup.

## Coverage and tradeoffs

The 505 inputs matched the recorded Arena hashes. All exit codes matched the previous build with 228 expected rejections, 265 expected acceptances, 12 permitted answers and zero declines. All 39 unit tests and 16 deep binder cases passed. The valid deep prefix passed and the damaged Init control was rejected. All 1,199 additional comparisons matched. The template and plain readers produced identical dumps for init-prelude, the deep prefix and bugs/bvar-index-overflow.

The full suite used 296,981,945,377 guest instructions against 297,283,633,229 for 0.1.3 (−0.1015%). The 54 perf cases used 25,060,590,696 against 25,128,888,614 (−0.272%). There were 85 individual increases, including Std (+0.121%), Init (+0.070%), con-leche (+0.041%), CSLib (+0.038%) and Cedar (+0.025%). The intermediate build 310910c used fewer instructions on Mathlib (132,110,790,831) but peaked at 11,396,860 KiB. The selected candidate saves substantially more memory.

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
