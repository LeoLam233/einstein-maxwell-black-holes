#!/usr/bin/env bash
# Run from the root of a clean checkout. Extract only the verified source.
set -euo pipefail
export PYTHONDONTWRITEBYTECODE=1 PYTHONUTF8=1
paper="$PWD/02-exterior-classification"
(cd "$paper" && sha256sum --strict --check SHA256SUMS)
mkdir -p _ci
test ! -e _ci/C30R-Revised
tar -C _ci -xzf "$paper/lean/C30R-Revised-source.tar.gz"
cd _ci/C30R-Revised
sha256sum --strict --check --status SHA256SUMS
cmp "$paper/exterior-classification.tex" paper/exterior-classification.tex
preview="$paper/lean/preview"
while IFS= read -r -d '' file; do
    cmp "$file" "${file#"$preview/"}"
done < <(find "$preview" -type f -print0)
test "$(find "$preview" -type f | wc -l)" -eq 8
python3 verification/inputs.py
echo 'PASS frozen inputs, Paper II source and all eight browsable Lean files'
