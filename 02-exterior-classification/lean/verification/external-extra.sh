#!/usr/bin/env bash
# Check the project and all additional mathematical checks in the same independent environment.
# No source in verification/checks/ is an input of the production build.
set -euo pipefail
test "$#" -eq 5
project=$(pwd -P)
export ELAN_TOOLCHAIN=$(tr -d '\r\n' < lean-toolchain)
export LEAN_PATH= LEAN_SRC_PATH= LAKE_ARTIFACT_CACHE=
export LEAN_NUM_THREADS=3
mkdir -p "$1/independent" "$2" "$4"
out=$(realpath "$1/independent")
tmp=$(realpath "$2")
src=$(realpath "$3")
driver=$(realpath "$4")
extras=$(realpath "$5")
git -C "$src" diff --quiet HEAD --
test "$(git -C "$src" rev-parse HEAD)" = 0048ed71e784ecb5344de3c056cc415e8564f016
(cd "$src";sha256sum --check --status "$out/independent-checker-source.sha256")
{
  date -u -Ins
  python3 - "$driver" <<'PY'
from pathlib import Path as P
import sys
assert __debug__
d=P(sys.argv[1])
code=P('verification/WholeExternal.lean').read_text()
names=P('verification/modules.txt').read_text().splitlines()
extra=sorted(x.stem for x in P('verification/checks').glob('*.lean'))
assert len(names)==12264 and len(extra)==15 and len(set(names+extra))==12279
(d/'extended.txt').write_text('\n'.join(names+extra)+'\n')
assert code.count('mods.size == 12264')==1
code=code.replace('mods.size == 12264','mods.size == 12279')
needle='    modules := modules+1\n'
assert code.count(needle)==1
code=code.replace(needle,needle+'    IO.println s!"inventory {m} {d.constants.size}"\n')
(d/'WholeExtended.lean').write_text(code)
print('Exact same replay driver, enlarged module count and per-module reporting only.')
PY
  cp "$driver/WholeExtended.lean" "$driver/extended.txt" "$out/"
  cd "$src"
  export LAKE_CACHE_DIR="$src/.lake/checker-cache"
  bin=$(lean --print-prefix)/bin
  lean --version
  lake --no-cache env lean -R "$driver" -c "$driver/WholeExtended.c" "$driver/WholeExtended.lean"
  "$bin/leanc" -O3 -c "$driver/WholeExtended.c" -o "$driver/WholeExtended.o"
  python3 - "$driver" <<'PY'
from pathlib import Path as P
import sys
d=P(sys.argv[1])
rsp=P('.lake/build/bin/lean4lean.rsp').read_text().splitlines(True)
assert rsp[0].strip().endswith('/ir/Main.c.o.export"')
rsp[0]='"'+str(d/'WholeExtended.o')+'"\n'
(d/'WholeExtended.rsp').write_text(''.join(rsp))
PY
  "$bin/clang" -o "$driver/WholeExtended" "@$driver/WholeExtended.rsp"
  sha256sum "$driver"/{WholeExtended,WholeExtended.lean,WholeExtended.rsp,extended.txt}
  git diff --quiet HEAD --
  date -u -Ins
  cd "$project"
  echo 'PASS extended driver build'
} > "$out/extended-build.log" 2>&1
export LEAN_PATH="$extras" LAKE_CACHE_DIR="$project/.lake/c30r-verification-cache"
for item in verification/checks/*.lean; do
  m=$(basename "$item" .lean)
  sha256sum --check --status "$extras/$m.sha256"
done
echo "$(date -u -Ins) independent extended"
{
  date -u -Ins
  /usr/bin/time -v lake --no-cache env "$driver/WholeExtended" Readback "$driver/extended.txt" "$tmp/extended.tsv"
  date -u -Ins
} > "$tmp/extended-replay.log" 2>&1
grep -Fx 'PASS no withheld theorem, no separate replacement, no project axiom, no sorryAx, no other trust dependency' "$tmp/extended-replay.log"
for f in extended.tsv extended-replay.log; do
  gzip -n -5 -c "$tmp/$f" > "$out/$f.gz"
  gzip -dc "$out/$f.gz" | cmp "$tmp/$f" -
done
{ head -n 2 "$tmp/extended-replay.log"; grep '^modules=' "$tmp/extended-replay.log";tail -n 30 "$tmp/extended-replay.log"; } > "$out/extended-summary.log"
echo "$(date -u -Ins) independent extended PASS"
