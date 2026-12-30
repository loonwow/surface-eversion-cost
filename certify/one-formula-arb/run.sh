#!/bin/sh
# about 90 minutes on 4 cores
set -e
cd "$(dirname "$0")"; mkdir -p out; PY=${PY:-python3}
$PY check.py mid
$PY check.py ends
$PY check.py verdict | tee out/result.txt
