#!/bin/sh
# Compile the independent row counter.
set -eu
cd "$(dirname "$0")/.."
mkdir -p build
if command -v brew >/dev/null 2>&1 && prefix=$(brew --prefix boost 2>/dev/null); then
    set -- "$@" "-I$prefix/include"
fi
c++ -O3 -std=c++17 "$@" src/blocks.cpp -o build/blocks
