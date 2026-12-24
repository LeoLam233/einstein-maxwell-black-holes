#!/usr/bin/env bash
# Run at the project root after the main build. These checks never enter the project import path.
set -euo pipefail
test "$#" -ge 2
mkdir -p "$1" "$2"
out=$(realpath "$1")
tmp=$(realpath "$2")
shift 2
src=$(realpath verification/checks)
export LEAN_PATH="$tmp" LEAN_SRC_PATH= LAKE_ARTIFACT_CACHE= LAKE_CACHE_DIR="$(pwd -P)/.lake/c30r-verification-cache"
checker="$(lean --print-prefix)/bin/leanchecker"
python3 verification/combine.py "$tmp/Joint.check" > "$out/recombine.log"
cmp "$src/Joint.lean" "$tmp/Joint.check"
echo 'PASS reassembled mathematical excerpts are byte-identical to Joint.lean' >> "$out/recombine.log"
python3 verification/intrinsic.py "$tmp/Intrinsic.check" >> "$out/recombine.log"
cmp "$src/Intrinsic.lean" "$tmp/Intrinsic.check"
echo 'PASS reassembled intrinsic arguments are byte-identical to Intrinsic.lean' >> "$out/recombine.log"
mods=(RawCut Intrinsic Reduction Coverage Barriers Consequences Representative Unique Spin ClosedEnds EndDirections Endpoint Joint EndApplication Readback)
all=1
if test "$#" -ne 0; then mods=("$@"); all=0; fi
for m in "${mods[@]}"; do
  if test -e "$tmp/$m.olean" && test -e "$out/$m.log" && grep -q "^PASS $m$" "$out/$m.log"; then
    sha256sum --check --status "$tmp/$m.sha256"
    continue
  fi
  {
    date -u -Ins
    echo "elaboration and kernel check $m"
    lake --no-cache env lean -R "$src" -o "$tmp/$m.olean" "$src/$m.lean"
    lake --no-cache env "$checker" --verbose "$m"
    sha256sum "$src/$m.lean" "$tmp/$m.olean" | tee "$tmp/$m.sha256"
    date -u -Ins
    echo "PASS $m"
  } > "$out/$m.log" 2>&1
  echo "PASS $m"
done
if ((all)); then
  mapfile -t roots < <(cut -f2 verification/targets.tsv)
  {
    date -u -Ins
    /usr/bin/time -v lake --no-cache env lean --run verification/ChecksReplay.lean "${roots[@]}"
    date -u -Ins
  } > "$out/strict-replay.log" 2>&1
  echo 'PASS all public entries and additional proof tests in one strict, empty kernel'
fi
