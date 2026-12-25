#!/usr/bin/env bash
# Builds target/bee-lean. Needs rustc and the linker it calls (cc), nothing else: no cargo, no packages, no network.
#   ./build.sh
# pgo.profdata is a profile: it tells the compiler which code runs often. It changes the machine code, never an answer. A compiler that cannot use it builds the same
# program, only slower. rustc says little about that by itself (a warning when it cannot read the file, nothing when no function fits), so the last line here says it.
set -eu
cd "$(dirname "$0")"; here=$PWD
command -v rustc > /dev/null || { echo "build.sh: rustc is not in PATH" >&2; exit 1; }
mkdir -p target; log=target/build.log
flags=(--edition 2021 -C opt-level=3 -C debuginfo=1 -C codegen-units=1 -C relocation-model=static -C target-cpu=znver3 -C target-feature=-aes,-pclmulqdq,-rdrand,-rdseed,-sha,-sse4a,-vaes,-vpclmulqdq,-xsave,-xsavec,-xsaveopt,-xsaves -C llvm-args=-inline-threshold=2000 -C llvm-args=-x86-use-vzeroupper=false -C llvm-args=-tail-dup-placement-threshold=16 -C llvm-args=-enable-misched=false -C llvm-args=-regalloc-csr-first-time-cost=200 -C llvm-args=-enable-ext-tsp-block-placement -C llvm-args=-tail-dup-size=0 -C llvm-args=-unroll-threshold=600 -C llvm-args=-x86-cmov-converter=false -C llvm-args=-x86-br-merging-base-cost=-1 -C llvm-args=-mul-constant-optimization=false -C lto=fat "--remap-path-prefix=$here=/lke")
# A profile finds a function by its name, and rustc puts a number made from its own version into every name. This variable, which rustc has for its own tests, gives the version
# that goes into the names: the one the profile was made with. Without it another rustc finds no function in the profile. It changes nothing else.
export RUSTC_FORCE_RUSTC_VERSION="1.99.1 (58cf8f9c3 2026-10-13)"
compile() { rustc "${flags[@]}" "$@" -o target/bee-lean.new src/main.rs 2> "$log"; }
count() { grep -c "$1" "$log" || true; }
how=
if [ -s pgo.profdata ]; then
  use=(-C "profile-use=$here/pgo.profdata")
  # these two options ask LLVM for a line about each function that has counts in the profile and each that has none; they change nothing in the program
  if compile "${use[@]}" -C "llvm-args=-pgo-view-counts=text -pgo-warn-missing-function"; then
    n=$(count '^pgo-view-counts: '); no=$(count 'hash mismatch'); all=$((n + no + $(count 'no profile data available for function')))
    if why=$(grep -m1 'pgo\.profdata: ' "$log"); then how="WITHOUT the profile, rustc could not read it: ${why##*pgo.profdata: }"
    elif [ $((4 * n)) -lt "$all" ]; then how="WITHOUT a useful profile, it fits only $n of $all functions"
    else how="with the profile, it fits $n of $all functions, $no did not match, the others are not in it"; fi
  elif compile "${use[@]}"; then how="with the profile, but this compiler does not say how much of it fits"
  else echo "build.sh: rustc failed with the profile: $(grep -m1 '^error' "$log" || echo "no reason given"); trying without it" >&2; fi
fi
if [ -z "$how" ]; then compile || { cat "$log" >&2; exit 1; }; how="WITHOUT the profile"; fi
mv target/bee-lean.new target/bee-lean
echo "build.sh: built target/bee-lean $how ($(rustc --version))"
