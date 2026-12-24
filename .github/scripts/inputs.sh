#!/usr/bin/env bash
# Run from the root of a clean checkout. Extract only the verified source.
set -euo pipefail
export PYTHONDONTWRITEBYTECODE=1 PYTHONUTF8=1
paper="$PWD/02-exterior-classification"
(cd "$paper" && sha256sum --strict --check SHA256SUMS)
mkdir -p _ci
test ! -e _ci/exterior-classification-lean
tar -C _ci -xzf "$paper/lean/exterior-classification-lean.tar.gz"
cd _ci/exterior-classification-lean
sha256sum --strict --check --status SHA256SUMS
cmp "$paper/exterior-classification.tex" paper/exterior-classification.tex
cmp "$paper/LICENSE-PAPER" paper/LICENSE-PAPER
cmp "$paper/lean/LICENSE-MIT" LICENSE-MIT
python3 verification/inputs.py
python3 verification/paper_index.py --preview "$paper/lean/preview"
echo 'PASS proof inputs, manuscript, license files and browsable Lean sources'
