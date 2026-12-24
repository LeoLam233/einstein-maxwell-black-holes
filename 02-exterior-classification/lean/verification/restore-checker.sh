#!/usr/bin/env bash
# Restore just the pinned, unmodified upstream source commit (shallow boundary).
# An empty fresh location is required. Does not read or modify a user repository.
set -euo pipefail
test "$#" -eq 1
test ! -e "$1"
test ! -L "$1"
unset GIT_DIR GIT_WORK_TREE GIT_INDEX_FILE GIT_COMMON_DIR GIT_ALTERNATE_OBJECT_DIRECTORIES GIT_OBJECT_DIRECTORY
export GIT_CONFIG_NOSYSTEM=1 GIT_CONFIG_GLOBAL=/dev/null GIT_TERMINAL_PROMPT=0
dir=$(cd "$(dirname "$0")/checker" && pwd -P)
rev=0048ed71e784ecb5344de3c056cc415e8564f016
p=94ca9a847499f95229bd545d7d12bbf90b72211eb8cae1fd6d3ac89548244c4e
s=2fd0c5ce20269b656974be2d41a6937216ef3d439167e11f2ed95a173ff7e233
(cd "$dir"
  printf '%s  %s\n' "$p" lean4lean.pack "$s" source.sha256 | sha256sum --check --status
)
mkdir "$1"
cd "$1"
git init -q --template= --object-format=sha1
printf '%s\n' "$rev" > .git/shallow
git index-pack --stdin < "$dir/lean4lean.pack"
git checkout --detach --quiet "$rev"
test "$(git rev-parse HEAD)" = "$rev"
git fsck --full --no-dangling
test "$(git rev-list --count HEAD)" = 1
test "$(git ls-files | wc -l)" = 125
git rev-list --objects HEAD |cut -d ' ' -f1|sort|cmp - <(git cat-file --batch-all-objects --batch-check='%(objectname)' | sort)
git ls-files -z | sort -z | xargs -0 sha256sum |cmp - "$dir/source.sha256"
cmp LICENSE "$dir/LICENSE"
git diff --quiet HEAD --
test -z "$(git ls-files --others --exclude-standard)"
echo "PASS offline Git source checkout $rev with exactly 125 files and no additional objects"

