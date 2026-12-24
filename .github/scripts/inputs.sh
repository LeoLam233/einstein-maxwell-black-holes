#!/usr/bin/env bash
# Run from the root of a clean checkout. All Lean inputs are tracked files.
set -euo pipefail
export PYTHONDONTWRITEBYTECODE=1 PYTHONUTF8=1
mkdir -p _ci
cd 02-exterior-classification
sha256sum --strict --check SHA256SUMS
cd lean
sha256sum --strict --check --status SHA256SUMS
python3 verification/prepare.py
python3 verification/inputs.py
python3 verification/paper_index.py
echo 'PASS manuscript, licenses, tracked sources, Lake inputs and paper index'
