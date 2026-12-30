#!/bin/sh
cd "$(dirname "$0")" && rustc --edition 2021 -C opt-level=3 -C target-cpu=native -C overflow-checks=on -C codegen-units=1 -o cert src/main.rs
