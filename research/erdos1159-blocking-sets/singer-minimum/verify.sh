#!/bin/sh
set -eu
cd "$(dirname "$0")"
build=$(mktemp -d "${TMPDIR:-/tmp}/singermin13.XXXXXX")
trap 'rm -f "$build/search"; rmdir "$build"' EXIT
"${CXX:-c++}" -O3 -std=c++17 search.cpp -o "$build/search"
"${PYTHON:-python3}" verify.py "$build/search"
