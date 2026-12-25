#!/usr/bin/env bash
# Rebuild the Lake profile in a separate directory.
set -euo pipefail
export LC_ALL=C
source_file=$(realpath "${1:?expected a Lake export}")
out="${2:-target/lake-build}"
root=$(cd "$(dirname "$0")/.." && pwd)
cd "$root"
expected=8f8ca42106ab5133a6a708efdb516316e9f4a65745c732adddc56fed0a37b61c
got=$(sha256sum "$source_file" | cut -d' ' -f1)
if [ "$got" != "$expected" ] || grep -q "$got" bench/inputs.csv;then
  echo 'Expected the independent Lake export used to train this build.' >&2
  exit 1
fi
mkdir -p "$(dirname "$out")"
mkdir "$out"
cp -R src build.sh run "$out/"
cd "$out"
# Use exactly the release options through the compile() function.
sed '/^count()/,$d' build.sh >train.sh
cat >>train.sh <<'TRAIN'
compile -C profile-generate="$PWD/target"
mv target/bee-lean.new target/train
TRAIN
bash train.sh
LLVM_PROFILE_FILE="$PWD/target/train.profraw" target/train "$source_file"
llvm-profdata merge target/train.profraw -o pgo.profdata
bash build.sh
