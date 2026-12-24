#!/usr/bin/env bash
# Start from a clean project with source links prepared. See README.md for external package preparation.
set -euo pipefail
test "$#" -eq 1
export PYTHONDONTWRITEBYTECODE=1 PYTHONUTF8=1
test -f SHA256SUMS
sha256sum --check --status SHA256SUMS
test ! -e .lake/build
test ! -e "$1"
mkdir -p "$1"
work=$(realpath "$1")
rec="$work/records"
mkdir -p "$rec/independent" "$rec/controls" "$work/tables"
python3 verification/inputs.py --externals
bash verification/build.sh "$rec"
bash verification/project-audit.sh "$rec" "$work/tables" | tee "$rec/audit-stages.log"
python3 verification/certificate.py "$rec" --record | tee "$rec/certificate.log"
bash verification/checks.sh "$rec/obligations" "$work/checks" | tee "$rec/extra-stages.log"
bash verification/extended-audit.sh "$rec" "$work/tables" "$work/checks" | tee "$rec/obligations/expanded-stages.log"
bash verification/duplicate-origins.sh "$rec" "$work/checks" | tee "$rec/duplicate-origins-stages.log"
bash verification/duplicate-binders.sh "$rec"
python3 -u verification/duplicate-origins.py "$rec" | tee "$rec/duplicate-origins/summary.log"
bash verification/restore-checker.sh "$work/lean4lean" | tee "$rec/independent/offline-source.log"
bash verification/external-build.sh "$work/lean4lean" "$rec/independent"
bash verification/kernel-controls.sh "$rec" "$work/lean4lean" | tee "$rec/controls/check.log"
bash verification/external-strict-build.sh "$work/lean4lean" "$work/l4strict" "$rec/independent"
bash verification/external-replay.sh "$rec" "$work/tables" "$work/lean4lean" "$work/l4strict" | tee "$rec/independent/stages.log"
bash verification/external-extra.sh "$rec" "$work/tables" "$work/lean4lean" "$work/l4checks" "$work/checks" | tee "$rec/independent/extra-stages.log"
bash verification/census.sh "$rec" "$work/tables" | tee "$rec/independent/census-stages.log"
python3 verification/reconcile.py "$rec" | tee "$rec/reconciliation.log"
python3 verification/census.py "$rec" | tee "$rec/independent/census-coverage.log"
python3 verification/environment.py "$rec/toolchain-and-external.tsv.gz" --record | tee "$rec/external-inputs.log"
python3 verification/origins.py "$rec" | tee "$rec/origins.log"
sha256sum --check --status SHA256SUMS
python3 verification/paper_index.py --records "$rec" | tee "$rec/paper-index.log"
echo 'PASS Lean verification and paper index'
echo "$rec"
