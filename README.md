# lean-meat

A single-threaded Lean 4 proof checker for Linux x86-64-v3 with ADX.
This experimental fork builds on [bee-lean at f7d7975](https://github.com/ma4ypic4y/bee-lean/tree/f7d797550b83c3402fed4245b8bcfaade617c187).
It inherits the original kernel, assembly and test suite.
It has no formal verification of consistency.

[Local measurements, regressions and coverage](BENCHMARKS.md)

## Build and check

Use Rust 1.99.1 or 1.100.0 and a system linker. No network access is needed for the build.

```sh
bash build.sh
./run path/to/export.ndjson
bash tests/run.sh
```

The program reads lean4export NDJSON 3.1 or 3.2. Exit 0 means accepted relative to the declared axioms, 1 means rejected and 2 means declined. Limits include nesting depth and CPU features. The inherited tests allow a decline on negative inputs. See [upstream limits](https://github.com/ma4ypic4y/bee-lean/tree/f7d797550b83c3402fed4245b8bcfaade617c187#limits).

## 0.1.5

* Combine the level-parameter flag and binder range in the instantiation loop.
* Store each instantiation cache entry in 44 bytes while keeping the following tables aligned.
* Reuse the two original child registers for short comparison programs that preserve them.

## 0.1.4

* Read Pi bodies from the node records in both readers. This removes a separate table indexed by file node.
* Store instantiation results in 48-byte slots, preserve the original hash across file misses and load arguments directly into the join register.
* Align equality keys to cache lines and hash the folded halves. Reuse an answer only after comparing the full occupied key. Reduce the capacity of the level and lift caches.

## 0.1.3

* Keep the compact expression layout. When a 16-bit span saturates, recover the full de Bruijn range before subtracting a binder or materializing an environment. The context can now hold up to 98,303 entries. Additional resource limits still apply, including the 16-bit serial for engine cells.
* Stop comparing long chains of dependent contexts after 32 steps and recheck the term on a miss.
* Store up to eight words per equality key. Larger questions go to the ordinary checker without caching. Each cached answer still requires an exact match.

Run `python3 tests/deep_binders.py ./run` after building to exercise correct and incorrect types, adjacent binders and loose variables at depths 65,534 through 65,537.

## 0.1.2

* Both evaluators handle zero and one raised to every positive exponent through 2³² − 1. Zero raised to zero remains one. Larger bases retain the previous resource budget.
* Short equality cache entries compare their first four words, including length and generation. Longer entries still compare all remaining words.

## 0.1.1

* The literal table stores one digest per immutable big natural. Keys compare every limb when digests coincide. OR and XOR operate on four limbs at a time with a scalar tail.
* Substitution and free variable abstraction return trivial answers before entering recursive functions. The wide-variable search stops when the minimum possible index has been found.
* The engine borrows stack keys for lookups in its growing fallback table. Only insertion requires an owned key.

## Earlier changes

* Nested inductives now check the parameter prefix of a direct recursive argument even when the enclosing container has no field of that parameter type. This aligns the verdict on nested-nonuniform-param with Lean. Other shapes of nested argument still rely on the inherited checks.
* The bundled compiler profile was collected on the Lake export from Lean 4.36.0 using Rust 1.99.1. See arena/train.sh for the procedure. The build reuses the upstream symbol naming convention for profile matching. The profile targets throughput on libraries. The profile predates several optimizations. See BENCHMARKS.md for exact coverage.

* The fast reader keeps operands in an existing SIMD register while resolving a collision and postpones the second set load until needed.
* The file table starts with twice as many slots within the original size bounds. Growth still starts at two-thirds occupancy. This trades memory for fewer probes.
* The cache of positive equality answers grows from 131072 to 1048576 entries. The key length selects groups of 4, 8 or 16 words to hash. A hit requires every occupied word to match.
* The initial equality comparison reuses the variable lookups already completed by Kernel::one. Recursive comparisons and audit entry points retain their lookups.

The checker has no persistent state between executions. No test names, expected answers or export hashes enter the checker. The hardware benchmark script checks the input digest outside the measured process.

## Local Arena integration

Use [Arena revision a494a54c](https://github.com/leanprover/lean-kernel-arena/tree/a494a54c366213c1e6d23bcf1b019c98fcdd880d). Copy this source directory to checkers/lean-meat in a local Arena checkout, excluding target. Copy arena/lean-meat.yaml to checkers/lean-meat.yaml. From the Arena checkout run

```sh
uv run lka.py build-checker lean-meat
uv run lka.py build-test mathlib
uv run lka.py run --checker lean-meat --test mathlib
```

For a paired local measurement, build the original and the fork with the same compiler, then run the following with the dependencies of lka.py installed and perf enabled.

```sh
python3 arena/benchmark.py /path/to/arena /path/to/mathlib.ndjson /path/to/bee-lean .
```

The script calls Arena's run_checker_on_test in ABBA order. It stops on a wrong verdict or missing hardware counts. It performs local measurements only. The YAML uses a local source directory and contains no remote submission.

## Licence

The upstream MIT + NO CLAUDE terms apply to this derivative. See LICENSE and NOTICE for the complete terms and third-party material.
