#!/bin/sh
set -eu
cd "$(dirname "$0")"
unset LEAN_PATH LEAN_SRC_PATH
case "${1-}" in
  "") through=6 ;;
  --quick) through=5 ;;
  *) echo "Usage: sh verify.sh [--quick]" >&2; exit 2 ;;
esac
lake build
lake --no-build build
lake env lean --version
lake env python3 -Bu check_lean.py
lake env leanchecker -v EdgeCore CutRule Cuts Profile Check Certificate FastCheck FastProof \
  Solver Sensitivity EdgeLimit Twins Controls Measure Rooted Tree Extend Seeds Five Bridge Sharp Hierarchy
export LEAN_NUM_THREADS=1
python3 -Bu check_data.py --through "$through"
python3 -Bu check_twins.py
lake env python3 -Bu check_hierarchy.py
python3 -Bu summarize.py
python3 -Bu order_check.py
