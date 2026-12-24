#!/usr/bin/env bash
# Independent census of the entire imported environment, not just the project.
set -euo pipefail
test "$#" = 2
E=$(realpath "$1")
B=$(realpath "$2")
export LEAN_PATH= LEAN_SRC_PATH= LAKE_ARTIFACT_CACHE=
export LAKE_CACHE_DIR="$(pwd -P)/.lake/c30r-verification-cache"
f="$B/import-census.tsv"
mkdir -p "$E/independent"
{
    date -u -Ins
    sha256sum verification/{ImportCensus.lean,census.sh}
    /usr/bin/time -v lake --no-cache env lean --run verification/ImportCensus.lean C30RPublishedAndActualSectionEndAcceptance "$f"
    date -u -Ins
} > "$E/independent/import-census.log" 2>&1
gzip -5 -n -c "$f" > "$E/independent/import-census.tsv.gz"
gzip -dc "$E/independent/import-census.tsv.gz" |cmp "$f" -
grep -E '^modules=|^PASS ' "$E/independent/import-census.log"
