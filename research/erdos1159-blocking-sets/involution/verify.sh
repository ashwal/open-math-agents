#!/bin/sh
set -eu
cd "$(dirname "$0")"
build=$(mktemp -d "${TMPDIR:-/tmp}/blocking13.XXXXXX")
trap 'rm -f "$build/enum"; rmdir "$build"' EXIT
"${CXX:-c++}" -std=c++17 -O3 enum.cpp -o "$build/enum"
"${PYTHON:-python3}" verify.py "$build/enum"
