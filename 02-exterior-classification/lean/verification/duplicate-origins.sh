#!/usr/bin/env bash
# Read the direct kernel and module data, independently of their printed attribution.
set -euo pipefail
test "$#" -eq 2
rec=$(realpath "$1")
checks=$(realpath "$2")
out="$rec/duplicate-origins"
mkdir -p "$out"
export LEAN_PATH= LEAN_SRC_PATH= LAKE_ARTIFACT_CACHE=
export LAKE_CACHE_DIR="$(pwd -P)/.lake/c30r-verification-cache"
envsrc="$(lean --print-prefix)/src/lean/Lean/Environment.lean"
for run in production expanded; do
    if test "$run" = production;then
        modules=verification/modules.txt
        target=C30RPublishedAndActualSectionEndAcceptance
    else
        modules="$rec/obligations/supplemented.txt"
        export LEAN_PATH="$checks"
        target=Readback
    fi
    {
        date -u -Ins
        sha256sum "$envsrc" verification/DuplicateOrigins.lean verification/duplicate-origins.sh "$modules"
        /usr/bin/time -v lake --no-cache env lean --run verification/DuplicateOrigins.lean "$target" "$modules" "$out/$run.tsv"
        date -u -Ins
    } >"$out/$run.log" 2>&1
    grep '^projectModules=' "$out/$run.log"
    grep '^PASS module index' "$out/$run.log"
done
