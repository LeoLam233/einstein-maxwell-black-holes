#!/usr/bin/env bash
# Run at the project root. Both executables are independent of the production build.
set -euo pipefail
test "$#" -ge 4
mkdir -p "$1/independent" "$2"
out=$(realpath "$1/independent")
tmp=$(realpath "$2")
source=$(realpath "$3")
driver=$(realpath "$4")
shift 4
export LEAN_PATH= LEAN_SRC_PATH= LAKE_ARTIFACT_CACHE=
export LAKE_CACHE_DIR="$(pwd -P)/.lake/c30r-verification-cache"
target=C30RPublishedAndActualSectionEndAcceptance
test -f ".lake/build/lib/lean/$target.olean"
test -x "$driver/WholeExternal"
test -x "$source/.lake/build/bin/lean4lean"
(cd "$source";git diff --quiet HEAD --;sha256sum --check --status "$out/independent-checker-source.sha256")
tasks=(full strict)
if test "$#" -gt 0; then tasks=("$@"); fi
for part in "${tasks[@]}"; do
  case "$part" in
    full) cmd=("$source/.lake/build/bin/lean4lean" --fresh --verbose "$target");;
    strict) cmd=("$driver/WholeExternal" "$target" verification/modules.txt "$tmp/independent.tsv");;
    *) exit 2;;
  esac
  echo "$(date -u -Ins) independent $part"
  {
    date -u -Ins
    sha256sum "${cmd[0]}"
    /usr/bin/time -v lake --no-cache env "${cmd[@]}"
    date -u -Ins
  } > "$tmp/$part-replay.log" 2>&1
  if test "$part" = full; then
    grep -E '^checked [0-9]+ declarations' "$tmp/$part-replay.log"
  else
    grep '^PASS no withheld theorem' "$tmp/$part-replay.log"
    gzip -n -5 -c "$tmp/independent.tsv" > "$out/independent.tsv.gz"
    gzip -dc "$out/independent.tsv.gz" | cmp "$tmp/independent.tsv" -
    if test -e "$out/../whole.tsv.gz"; then
      gzip -dc "$out/../whole.tsv.gz" | cmp "$tmp/independent.tsv" -
      echo 'The stock and independent strict tables match byte for byte.'
    fi
  fi
  gzip -n -5 -c "$tmp/$part-replay.log" > "$out/$part-replay.log.gz"
  gzip -dc "$out/$part-replay.log.gz" | cmp "$tmp/$part-replay.log" -
  { head -n 3 "$tmp/$part-replay.log"; tail -n 30 "$tmp/$part-replay.log"; } > "$out/$part-summary.log"
  echo "$(date -u -Ins) independent $part PASS"
done
