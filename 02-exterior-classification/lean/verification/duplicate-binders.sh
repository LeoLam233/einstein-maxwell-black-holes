#!/usr/bin/env bash
# Read the two original raw files without merging their import environments.
set -euo pipefail
test "$#" -eq 1
out=$(realpath "$1")/duplicate-origins
mkdir -p "$out"
export LEAN_PATH= LEAN_SRC_PATH= LAKE_ARTIFACT_CACHE=
{
  date -u -Ins
  sha256sum verification/DuplicateBinders.lean verification/duplicate-binders.sh
  for m in DOC_ACTUAL_FIXED_SPHERE_CONNECTOR_WINDOW DOC_ACTUAL_FIRST_ARRIVAL_WINDOW; do
    sha256sum "proof/$m.lean" ".lake/build/lib/lean/$m.olean"
  done
  lean --run verification/DuplicateBinders.lean >"$out/leaf-differences.txt"
  grep -xE 'PASS both explicit theorem occurrences.*' "$out/leaf-differences.txt"
  sha256sum "$out/leaf-differences.txt"
  date -u -Ins
} >"$out/binders.log" 2>&1
echo 'PASS raw binder diagnostic'
