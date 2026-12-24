#!/usr/bin/env bash
# Run at the project root with .lake/packages already populated from the lock.
set -euo pipefail
test $# -eq 1
mkdir -p "$1"
evidence=$(cd "$1" && pwd -P)
test ! -e "$evidence/run.log"
export LEAN_PATH= LEAN_SRC_PATH= LAKE_ARTIFACT_CACHE=
export LAKE_CACHE_DIR="$(pwd -P)/.lake/c30r-verification-cache"
unset LEAN_SYSROOT LEAN_INSTALL_DIR LEAN_OVERRIDE_LEAN_GITHASH || true
exec > "$evidence/run.log" 2>&1
trap 'echo "status $?"; date -u -Ins' EXIT
date -u -Ins
pwd -P
lean --version
lake --version
python3 --version
python3 verification/inputs.py --externals
test ! -e .lake/build
test ! -e "$LAKE_CACHE_DIR"
test -z "$(find proof -name '*.olean' -print -quit)"
target=C30RPublishedAndActualSectionEndAcceptance
lake --no-cache env bash -c 'pwd -P; printf "%s\n" "$LEAN_PATH" "$LEAN_SRC_PATH" "$LAKE_CACHE_DIR" "$LAKE_ARTIFACT_CACHE"' >"$evidence/paths.txt"
test -z "$(find .lake/build -name '*.olean' -print -quit 2>/dev/null || true)"
echo "Zero initial project objects. Locked dependencies only."
date -u -Ins
echo "lake --no-cache build +$target:olean"
/usr/bin/time -v lake --no-cache build "+$target:olean" >"$evidence/build.log" 2>&1 || { rc=$?; echo "build exit $rc"; exit $rc; }
echo 'build exit 0'
date -u -Ins
python3 verification/inputs.py --objects
checker="$(lean --print-prefix)/bin/leanchecker"
sha256sum "$checker"
echo "lake --no-cache env $checker --fresh --verbose $target"
/usr/bin/time -v lake --no-cache env "$checker" --fresh --verbose "$target" >"$evidence/kernel.log" 2>&1 || { rc=$?; echo "checker exit $rc"; exit $rc; }
echo 'checker exit 0'
date -u -Ins
python3 verification/inputs.py --objects --externals
