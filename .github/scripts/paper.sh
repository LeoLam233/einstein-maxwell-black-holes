#!/usr/bin/env bash
# Reproduce the distributed PDF with the pinned Ubuntu 24.04 TeX Live packages.
set -euo pipefail
scripts="$PWD/.github/scripts"
paper="$PWD/02-exterior-classification"
mkdir _ci/texlive _ci/paper
cd _ci/texlive
while read -r digest package; do
    mkdir -p "$(dirname "$package")"
    curl --fail --silent --show-error --location --retry 4 --retry-all-errors \
        --max-time 240 "https://archive.ubuntu.com/ubuntu/$package" -o "$package"
    printf '%s  %s\n' "$digest" "$package" | sha256sum -c -
    dpkg-deb -x "$package" tree
done < "$scripts/texlive.sha256"
# shellcheck source=env-texlive.sh
source "$scripts/env-texlive.sh"
cd ../paper
cp "$paper/exterior-classification.tex" .
for n in 1 2 3 4; do
    pdflatex -no-shell-escape -halt-on-error -file-line-error -recorder \
        -interaction=batchmode exterior-classification.tex || {
        tail -n 60 exterior-classification.log
        exit 1
    }
    sha256sum exterior-classification.{pdf,aux,toc,out} | tee "pass-$n.sha256"
done
cmp pass-3.sha256 pass-4.sha256
grep -F '76 pages,' exterior-classification.log
if grep -E 'Warning:|Overfull|Underfull|Rerun to|Missing character' exterior-classification.log |
    grep -vF 'Package epstopdf Warning: Shell escape feature is not enabled.'; then
    exit 1
fi
cmp "$paper/exterior-classification.pdf" exterior-classification.pdf
echo 'PASS all 76 pages, stable references and byte-identical PDF'
