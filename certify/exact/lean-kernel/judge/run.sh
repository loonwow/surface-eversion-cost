#!/bin/bash
# Copies the proof files and the statement file into a temporary folder and runs Lean's judge there.
set -e
here="$(cd "$(dirname "$0")" && pwd)"
src="${SRC:-$here/../src}"
work="$(mktemp -d)"
cp "$src"/*.lean "$here"/{Challenge.lean,lakefile.toml,lake-manifest.json,lean-toolchain,comparator.json} "$work"/
cd "$work"
lake comparator "$@"
