#!/bin/sh
set -eu
cd "$(dirname "$0")"
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
mkdir "$work/RelRoots"
cp Fixed.lean lean/*.lean "$work/"
cp lean/RelRoots/*.lean "$work/RelRoots/"
cd "$work"
printf 'leanprover/lean4:v4.19.0\n' > lean-toolchain
"${LEAN:-lean}" --version | grep -F 'version 4.19.0,' ||
  { echo 'Lean 4.19.0 is required' >&2; exit 1; }
export LEAN_PATH=.
if grep -n -w -E 'sorry|admit|axiom|unsafe|native_decide|implemented_by' ./*.lean RelRoots/*.lean; then
  exit 1
fi
for m in Fixed RelRoots/Ring RelRoots/Powers RelRoots/Field RelRoots/Order RelRoots/Rationals RelRoots/Sequences RelRoots/Reals Positive Estimates; do
  echo "$m"
  "${LEAN:-lean}" -j1 -o "$m.olean" "$m.lean" > results 2>&1 ||
    { cat results; exit 1; }
  cat results
  if grep -E 'sorry|warning:|error:' results; then exit 1; fi
done
