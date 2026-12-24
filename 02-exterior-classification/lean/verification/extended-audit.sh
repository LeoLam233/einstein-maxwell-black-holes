#!/usr/bin/env bash
# Independent tabulation of all supplementary names, using unmodified production objects.
set -euo pipefail
test "$#" -eq 3
mkdir -p "$1/obligations" "$2"
rec=$(realpath "$1")
out="$rec/obligations"
tmp=$(realpath "$2")
checks=$(realpath "$3")
export LEAN_PATH="$checks" LEAN_SRC_PATH= LAKE_ARTIFACT_CACHE=
export LAKE_CACHE_DIR="$(pwd -P)/.lake/c30r-verification-cache" PYTHONDONTWRITEBYTECODE=1
for item in verification/checks/*.lean; do
  m=$(basename "$item" .lean)
  grep -qx "PASS $m" "$out/$m.log"
  sha256sum --check --status "$checks/$m.sha256"
done
python3 - "$tmp" <<'PY'
from pathlib import Path
import sys
if not __debug__:raise RuntimeError('Use Python without -O')
tmp=Path(sys.argv[1])
mods=Path('verification/modules.txt').read_text().splitlines()
extra=sorted(p.stem for p in Path('verification/checks').glob('*.lean'))
assert len(extra)==15 and len(set(mods+extra))==12279
(tmp/'supplemented.txt').write_text('\n'.join(mods+extra)+'\n')
src=Path('verification/CollectedAxioms.lean').read_text()
changes=[('import C30RPublishedAndActualSectionEndAcceptance','import Readback'),
         ('"verification/modules.txt"','(← IO.getEnv "C30R_AUDIT_MODULES").get!'),
         ('modCount == mods.size && nThms','modCount == mods.size && mods.size == 12279 && nThms')]
for a,b in changes:
    assert src.count(a)==1
    src=src.replace(a,b)
(tmp/'ExpandedCollector.lean').write_text(src)
PY
cp "$tmp"/{ExpandedCollector.lean,supplemented.txt} "$out/"
record () {
    local name=$1
    shift
    { date -u -Ins; /usr/bin/time -v "$@"; date -u -Ins; } > "$out/$name.log" 2>&1
}
compress () {
    gzip -n -5 -c "$tmp/$1" > "$out/$1.gz"
    gzip -dc "$out/$1.gz" | cmp "$tmp/$1" -
}
export C30R_AUDIT_MODULES="$tmp/supplemented.txt" C30R_AXIOM_REPORT="$tmp/expanded-axioms.tsv"
echo "$(date -u -Ins) Supplemented collector"
record expanded-collector lake --no-cache env lean "$tmp/ExpandedCollector.lean"
grep '^PASS Lean.collectAxioms modules=12279' "$out/expanded-collector.log"
compress expanded-axioms.tsv
echo "$(date -u -Ins) Supplemented graph"
record expanded-terms lake --no-cache env lean --run verification/Dependencies.lean Readback "$tmp/supplemented.txt" "$tmp/expanded-graph.tsv"
grep 'indirection failures 0' "$out/expanded-terms.log"
compress expanded-graph.tsv
compress expanded-graph.tsv.modules
echo "$(date -u -Ins) Supplemented occurrences"
record expanded-occurrences lake --no-cache env lean --run verification/Occurrences.lean Readback "$tmp/supplemented.txt" "$tmp/expanded-copies.tsv"
grep -x 'total occurrences with direct sorry 0' "$out/expanded-occurrences.log"
compress expanded-copies.tsv
python3 -u verification/extended-trust.py "$rec" | tee "$out/expanded-trust.log"
