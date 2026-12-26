#!/bin/sh
set -eu
cd "$(dirname "$0")"
python3 -B check.py
python3 -B mixed.py
python3 -B limits.py
if [ "${1-}" = native ]; then
    exe=$(mktemp ./cgcheck.XXXXXXXX)
    trap 'rm -f "$exe"' EXIT
    cc -std=c11 -O1 -ffp-contract=off -DUSE_FLOAT native.c -o "$exe" -lm
    "$exe"
    cc -std=c11 -O1 -ffp-contract=off native.c -o "$exe" -lm
    "$exe"
fi
