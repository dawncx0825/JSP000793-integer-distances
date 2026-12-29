#!/usr/bin/env bash
# Run from a clean checkout with elan, Python 3, Git and curl on PATH.
set -euo pipefail
cd "$(dirname "$0")"
python3 fetch_upper.py
lake --version
lake exe cache get $(grep -h '^import Mathlib' Erdos953Formalization/*.lean JSP793/*.lean | cut -d' ' -f2 | sort -u)
lake build
lake env lean Audit.lean
