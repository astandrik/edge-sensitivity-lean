#!/bin/sh
set -eu
cd "$(dirname "$0")"
unset LEAN_PATH LEAN_SRC_PATH
lake exe cache get Mathlib.Combinatorics.SimpleGraph.Connectivity.EdgeConnectivity \
  Mathlib.Combinatorics.SimpleGraph.Acyclic Mathlib.Combinatorics.SimpleGraph.Finite Mathlib.Algebra.BigOperators.Group.Finset.Basic
