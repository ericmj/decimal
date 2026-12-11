#!/bin/sh
# Downloads the General Decimal Arithmetic testcases, version 2.62, that
# test/decimal/dectest_test.exs runs, into test/dectest.
set -eu

url=https://speleotrove.com/decimal/dectest.zip
sha256=b70a224cd52e82b7a8150aedac5efa2d0cb3941696fd829bdbe674f9f65c3926

dir=$(cd "$(dirname "$0")" && pwd)/dectest
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT

curl -fsSL "$url" -o "$tmp/dectest.zip"
echo "$sha256  $tmp/dectest.zip" | shasum -a 256 -c - >/dev/null
rm -rf "$dir"
unzip -q "$tmp/dectest.zip" -d "$dir"
