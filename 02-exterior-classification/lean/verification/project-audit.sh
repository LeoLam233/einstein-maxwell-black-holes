#!/usr/bin/env bash
# Run at the project root after verification/build.sh. Use a private scratch directory.
set -euo pipefail
test "$#" -ge 2
mkdir -p "$1" "$2"
out=$(realpath "$1")
tmp=$(realpath "$2")
shift 2
export LEAN_PATH= LEAN_SRC_PATH= LAKE_ARTIFACT_CACHE=
export LAKE_CACHE_DIR="$(pwd -P)/.lake/c30r-verification-cache"
export PYTHONDONTWRITEBYTECODE=1
root=C30RPublishedAndActualSectionEndAcceptance
test -f ".lake/build/lib/lean/$root.olean"
scripts="$(pwd -P)/verification"
modules="$scripts/modules.txt"
mapfile -t targets < <(cut -f2 "$scripts/targets.tsv")
test "${#targets[@]}" -eq 9
stages=(inventory terms copies collector prints cache analysis basis whole endpoints)
if test "$#" -gt 0; then stages=("$@"); fi
record () {
    local name=$1
    shift
    {
        date -u -Ins
        /usr/bin/time -v "$@"
        date -u -Ins
    } > "$out/$name.log" 2>&1
}
compress () {
    gzip -n -5 -c "$1" > "$out/$2.gz"
    gzip -t "$out/$2.gz"
    gzip -dc "$out/$2.gz" | cmp "$1" -
}
for task in "${stages[@]}"; do
    echo "$(date -u -Ins) starting $task"
    case "$task" in
      inventory)
        python3 "$scripts/inputs.py" --objects --externals > "$out/verified-after-build.log"
        python3 "$scripts/receipts.py" "$out" --require-kernel | tee "$out/receipts.log"
        python3 "$scripts/scan.py" "$out" | tee "$out/source-scan.log"
        python3 "$scripts/lexical-review.py" "$out" | tee "$out/indicator-review.log"
        ;;
      terms)
        record dependency-run lake --no-cache env lean --run "$scripts/Dependencies.lean" "$root" "$modules" "$tmp/full.tsv"
        grep -q 'indirection failures 0' "$out/dependency-run.log"
        compress "$tmp/full.tsv" kernel-dependencies.tsv
        compress "$tmp/full.tsv.modules" environment-imports.tsv
        ;;
      copies)
        record occurrences lake --no-cache env lean --run "$scripts/Occurrences.lean" "$root" "$modules" "$tmp/duplicates.tsv"
        grep -qx 'total occurrences with direct sorry 0' "$out/occurrences.log"
        compress "$tmp/duplicates.tsv" duplicates.tsv
        ;;
      collector)
        export C30R_AXIOM_REPORT="$tmp/lean-axioms.tsv"
        record collector lake --no-cache env lean "$scripts/CollectedAxioms.lean"
        grep -q '^PASS Lean.collectAxioms modules=12264' "$out/collector.log"
        compress "$tmp/lean-axioms.tsv" lean-axioms.tsv
        ;;
      prints)
        record InspectShoulder lake --no-cache env lean "$scripts/InspectShoulder.lean"
        record InspectTargets lake --no-cache env lean "$scripts/InspectTargets.lean"
        if grep -E 'sorryAx|uses .sorry|error:' "$out"/Inspect{Shoulder,Targets}.log; then exit 3; fi
        ;;
      cache)
        mkdir -p "$out/axiom-review"
        python3 -u "$scripts/axiom-review.py" "$out" select | tee "$out/axiom-review/selection.log"
        record axiom-review/isolated lake --no-cache env lean --run "$scripts/IsolatedAxioms.lean" "$root" "$out/axiom-review/roots.txt" "$out/axiom-review/isolated.tsv"
        python3 -u "$scripts/axiom-review.py" "$out" confirm | tee "$out/axiom-review/model.log"
        ;;
      analysis)
        python3 -u "$scripts/trust.py" "$out/kernel-dependencies.tsv.gz" "$out" | tee "$out/trust.log"
        python3 -u "$scripts/analysis.py" "$out" | tee "$out/dependency-summary.log"
        ;;
      basis)
        record basis lake --no-cache env lean --run "$scripts/AxiomBase.lean" "$root" "$tmp/resolved-modules.tsv"
        grep -q '^PASS isolated standard axioms' "$out/basis.log"
        compress "$tmp/resolved-modules.tsv" resolved-modules.tsv
        ;;
      whole)
        record whole-project lake --no-cache env lean --run "$scripts/WholeProject.lean" "$root" "$modules" "$tmp/whole.tsv"
        grep -q '^PASS no withheld theorem' "$out/whole-project.log"
        compress "$tmp/whole.tsv" whole.tsv
        ;;
      endpoints)
        record strict-endpoints lake --no-cache env lean --run "$scripts/StrictReplay.lean" "$root" "${targets[@]}"
        grep -q '^OK .* selected constants accounted for, no sorryAx present' "$out/strict-endpoints.log"
        ;;
      *) echo "unknown task $task" >&2;exit 2;;
    esac
    echo "$(date -u -Ins) PASS $task"
done
