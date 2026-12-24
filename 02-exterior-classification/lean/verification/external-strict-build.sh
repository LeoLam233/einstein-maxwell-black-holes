#!/usr/bin/env bash
# Build an independent all-project driver linked against the unmodified checker objects.
set -euo pipefail
test "$#" -eq 3
project=$(pwd -P)
export ELAN_TOOLCHAIN=$(tr -d '\r\n' < lean-toolchain)
export LEAN_PATH= LEAN_SRC_PATH= LAKE_ARTIFACT_CACHE=
export LEAN_NUM_THREADS=3
mkdir -p "$2" "$3"
src=$(realpath "$1")
dest=$(realpath "$2")
out=$(realpath "$3")
cd "$src"
exec > "$out/external-strict-build.log" 2>&1
trap 'echo "exit $?";date -u -Ins' EXIT
date -u -Ins
test "$(git rev-parse HEAD)" = 0048ed71e784ecb5344de3c056cc415e8564f016
git diff --quiet HEAD --
sha256sum --check --status "$out/independent-checker-source.sha256"
export LAKE_CACHE_DIR="$src/.lake/checker-cache"
bin=$(lean --print-prefix)/bin
lean --version
lake --no-cache env lean -R "$project/verification" -c "$dest/WholeExternal.c" "$project/verification/WholeExternal.lean"
"$bin/leanc" -O3 -c "$dest/WholeExternal.c" -o "$dest/WholeExternal.o"
python3 - "$dest" <<'PY'
import pathlib,sys
D=pathlib.Path(sys.argv[1])
p=pathlib.Path('.lake/build/bin/lean4lean.rsp')
lines=p.read_text().splitlines(True)
assert lines[0].strip().endswith('/ir/Main.c.o.export"')
lines[0]='"'+str(D/'WholeExternal.o')+'"\n'
(D/'WholeExternal.rsp').write_text(''.join(lines))
PY
"$bin/clang" -o "$dest/WholeExternal" "@$dest/WholeExternal.rsp"
sha256sum "$project/verification/WholeExternal.lean" "$dest/WholeExternal" "$dest/WholeExternal.rsp"
git diff --quiet HEAD --
