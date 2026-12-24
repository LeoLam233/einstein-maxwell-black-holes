#!/usr/bin/env bash
# From the project root. Only the verifier is built in the dedicated directory.
set -eu -o pipefail
test $# -eq 2
project=$(pwd -P)
export ELAN_TOOLCHAIN=$(tr -d '\r\n' < lean-toolchain)
export LEAN_PATH= LEAN_SRC_PATH= LAKE_ARTIFACT_CACHE=
export LEAN_NUM_THREADS=3
mkdir -p "$1" "$2"
dest=$(realpath "$1")
out=$(realpath "$2")
cd "$dest"
exec > "$out/external-build.log" 2>&1
trap 'echo "exit $?";date -u -Ins' EXIT
date -u -Ins
rev=0048ed71e784ecb5344de3c056cc415e8564f016
if ! test -d .git; then
  git init -q
  git remote add origin https://github.com/digama0/lean4lean.git
  git -c http.version=HTTP/1.1 fetch --depth 1 origin "$rev"
  git checkout -q --detach FETCH_HEAD
fi
test "$(git rev-parse HEAD)" = "$rev"
git diff --quiet HEAD --
test -z "$(git ls-files --others --exclude-standard)"
git show -s --format='%H %s'
echo 'Original upstream toolchain pin and toolchain actually used'
cat lean-toolchain
lean --version
lake --version
export LAKE_CACHE_DIR="$dest/.lake/checker-cache"
mkdir -p .lake/packages
bat="$project/.lake/packages/batteries"
pin=$(python3 -c 'import json;print(json.load(open("lake-manifest.json"))["packages"][0]["rev"])')
test "$(git -C "$bat" rev-parse HEAD)" = "$pin"
git clone -q --local --no-hardlinks "$bat" .lake/packages/batteries
git -C .lake/packages/batteries remote set-url origin https://github.com/leanprover-community/batteries
git -C .lake/packages/batteries checkout -q --detach "$pin"
git -C .lake/packages/batteries rev-parse HEAD
git ls-files -z | sort -z |xargs -0 sha256sum > "$out/independent-checker-source.sha256"
/usr/bin/time -v lake --no-cache build lean4lean
git diff --quiet HEAD --
sha256sum .lake/build/bin/lean4lean
/usr/bin/time -v .lake/build/bin/lean4lean --fresh Init.Prelude
