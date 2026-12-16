#!/bin/sh
set -eu
cd "$(dirname "$0")"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
g++ -std=c++17 -O3 verify.cpp -lgmpxx -lgmp -o "$tmp/verify"
"$tmp/verify" < witnesses.txt
python3 check.py
