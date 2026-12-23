# Large library checking

## Goals for the next series

* Cold Mathlib run below 128 billion guest instructions, with a first milestone of 131.562 billion (3% below the local bee-lean baseline).
* Separate native target of under 20 seconds on a documented multicore host and under 6 GiB peak RSS. Record CPU, thread count and at least five alternating runs for wall time.
* Correct decisions on every fixed-outcome Arena case, no declines, crashes or timeouts. Record either-outcome cases separately. Keep the existing depth guard until a checked representation supports larger indices.

These are goals. Release 0.1.1 uses 132.829 billion guest instructions locally and declines bugs/bvar-index-overflow. See BENCHMARKS.md for limitations.

## Evidence

[Arena snapshot 13be6867](https://github.com/leanprover/lean-kernel-arena/tree/13be6867a8eadd123018a4004db4e880aa4bc70f) on 2026-12-23 had 24 entries and 504 tests. Among correct answers for each input, bee-lean won six of nine large exports and 14 of 54 perf cases. Diesis won con-leche and navier-stokes-euler. AITP won reachability. Hyperlean won 20 perf cases but also returned three wrong answers across the suite.

| Checker | Mathlib Ginst | Wall seconds | Peak GiB | Wrong | Skipped or failed |
|---|---:|---:|---:|---:|---:|
| bee-lean | 135.57 | 91.18 | 9.26 | 0 | 1 |
| Diesis | 148.39 | 22.04 | 5.96 | 0 | 0 |
| Gruszka | 410.58 | 18.72 | 1.94 | 0 | 1 |
| rpylean | 371.02 | 10.90 | 1.97 | 0 | 32 |

[Published runs](https://arena.lean-lang.org/results.json) used different workers. Wall times are observations only. Arena orders by false accepts, false rejects, Mathlib instruction cost and then declines.

## Experiments

1. Profile the full export. Measure time spent building, hashing and comparing equality keys. Try short exact comparisons and reuse only validated results.
2. Measure repeated application shapes and specialize frequent argument chains. Keep the general conversion checker for unresolved questions.
3. Study dependency masks and equivalence classes for closed terms. Require exact context, universe and generation checks before reuse. Audit answers against the plain evaluator.
4. Separate hot fields from cold metadata. Measure instructions, RSS and native time independently.
5. Prototype parallel proof checking with immutable declaration prefixes and private scratch state. Require all workers to succeed. Keep the single-threaded build available for Arena.
6. Evaluate incremental reuse separately from cold checks. Invalidate all affected dependents on any change in trusted inputs, rules or toolchain.

Save each variant independently. Compare with the last accepted build on identical inputs and compiler settings. Combine winners and retest because savings may overlap. Check malformed inputs, collisions, depth limits and the full suite. Never skip work based on file identity.
