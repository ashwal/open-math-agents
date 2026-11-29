#!/bin/sh
set -eu
cd "$(dirname "$0")"
build=$(mktemp -d "${TMPDIR:-/tmp}/prime24.XXXXXX")
trap 'rm -f "$build/enumerate"; rmdir "$build"' EXIT
"${CXX:-c++}" -O3 -std=c++17 enumerate.cpp -o "$build/enumerate"
"${PYTHON:-python3}" verify.py "$build/enumerate"
