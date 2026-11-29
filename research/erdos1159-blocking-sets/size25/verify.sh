#!/bin/sh
set -eu
cd "$(dirname "$0")"
build=$(mktemp -d "${TMPDIR:-/tmp}/prime25.XXXXXX")
trap 'rm -f "$build/search" "$build/test_bounds"; rmdir "$build"' EXIT
"${CXX:-c++}" -std=c++17 -O3 search.cpp -o "$build/search"
"${CXX:-c++}" -std=c++17 -O3 test_bounds.cpp -o "$build/test_bounds"
"$build/test_bounds"
"${PYTHON:-python3}" verify.py "$build/search" "$@"
