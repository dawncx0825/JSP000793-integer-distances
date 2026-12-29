#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
(
  cd lean
  lake --version
  lake exe cache get $(grep -h '^import Mathlib' JSP793/*.lean | cut -d' ' -f2 | sort -u)
  lake build Paper
)
python3 audit.py
(cd lean && lake env lean --run Replay.lean) | tee replay.log
