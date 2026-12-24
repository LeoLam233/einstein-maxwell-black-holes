#!/usr/bin/env bash
# Additional sensitivity controls only. No objects are emitted.
set -euo pipefail
test "$#" -eq 2
out=$(realpath "$1")
src=$(realpath "$2")
target=C30RPublishedAndActualSectionEndAcceptance
test -f ".lake/build/lib/lean/$target.olean"
test "$(git -C "$src" rev-parse HEAD)" = 0048ed71e784ecb5344de3c056cc415e8564f016
(cd "$src"; git diff --quiet HEAD --; sha256sum --check --status "$out/independent/independent-checker-source.sha256")
export LEAN_PATH="$src/.lake/build/lib/lean" LEAN_SRC_PATH= LAKE_ARTIFACT_CACHE=
export LAKE_CACHE_DIR="$(pwd -P)/.lake/c30r-verification-cache"
mkdir -p "$out/controls"
log="$out/controls/kernel-controls.log"
{
  date -u -Ins
  lean --version
  sha256sum verification/{KernelControls.lean,kernel-controls.sh,targets.tsv}
  sha256sum ".lake/build/lib/lean/$target.olean" "$src/.lake/build/lib/lean/Lean4Lean/Replay.olean"
  /usr/bin/time -v lake --no-cache env lean --run verification/KernelControls.lean "$target" verification/targets.tsv
  date -u -Ins
} > "$log" 2>&1
grep '^PASS each implementation' "$log"
test "$(grep -c '^ACCEPT ' "$log")" = 20
test "$(grep -c '^REJECT ' "$log")" = 38
grep 'Exit status: 0' "$log"
echo 'PASS actual acceptance and both rejection controls in the two implementations'
