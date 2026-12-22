#!/usr/bin/env bash
# Runs the small test files: tests/good must be accepted (exit 0), tests/bad must not be (exit 1 or 2). A crash or 60 seconds are wrong in both.
#   tests/run.sh [PROGRAM]      default: the program build.sh made
set -u
here=$(cd "$(dirname "$0")" && pwd); p=$(readlink -f "${1:-$here/../run}")
[ -x "$p" ] || { echo "tests/run.sh: no program at $p (build it first)" >&2; exit 2; }
one() {
  timeout 60 "$1" "$2" > /dev/null 2>&1; rc=$?
  case "$2 $rc" in */good/*" 0"|*/bad/*" "[12]) echo right;; *) echo "WRONG $(basename "$(dirname "$2")")/$(basename "$2") exit $rc";; esac
}
export -f one
out=$(find "$here/good" "$here/bad" -name '*.ndjson' | sort | xargs -P 4 -I{} bash -c 'one "$0" "$1"' "$p" {})
grep WRONG <<< "$out"
r=$(grep -c '^right$' <<< "$out"); n=$(wc -l <<< "$out")
echo "$r of $n right"; [ "$r" = "$n" ]
