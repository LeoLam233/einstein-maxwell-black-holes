# Paper II · Lean sources and verification

The [frozen source archive](C30R-Revised-source.tar.gz) contains all 12,264 project modules, 15 supplementary checks, the locked dependency manifest, the independent checker source and the [manuscript](../exterior-classification.tex). The files in `preview/` are exact copies for reading on GitHub. Extract the archive to build the project.

## Reading the proof

| Question | Entry point |
| --- | --- |
| What geometric and causal hypotheses enter the proof? | [Foundations](preview/proof/INPUT_FOUNDATION.lean) and [geometric data](preview/verification/checks/RawCut.lean#L98) |
| How does (iii) express compactness away from open end tails? | [Equivalence on the closure of the original cut](preview/proof/C30REndDirections.lean#L480) |
| What is the precise conclusion? | [Classification target](preview/proof/CLASSIFICATION_TARGET_G_R2.lean) and [Theorem 1.2 with both converse realizations](preview/proof/C30RPaperClassification.lean#L34) |
| Which end estimates use (iii)? | [Estimates on the original cut](preview/proof/C30RPaperEndEstimates.lean#L21) |
| How are the statements recovered from the geometric data? | [Theorem 1.2 and Corollary 1.3](preview/verification/checks/Readback.lean#L203) |
| Which module imports the production proof? | [Top-level module](preview/proof/C30RPublishedAndActualSectionEndAcceptance.lean) |

The global constructions in Sections 18 and 19 are proved in the manuscript. The supplementary modules include checks of local steps in those arguments.

## Local reproduction

On Linux, start in `02-exterior-classification/` with Lean 4.34.1, Git, Python 3.11 or later, GNU time and the standard C build tools available. Use a fresh extraction and an unused output directory. The dependency checkout and Mathlib cache download need network access. Allow several hours and ample disk space.

```bash
sha256sum --strict --check SHA256SUMS
tar -xzf lean/C30R-Revised-source.tar.gz
cd C30R-Revised
sha256sum --strict --check --status SHA256SUMS
cmp paper/exterior-classification.tex ../exterior-classification.tex
python3 verification/fetch-locked.py
lake --no-cache exe cache get
python3 verification/inputs.py --externals
bash verification/full-check.sh ../C30R-run
```

## GitHub Actions

The [manual workflow](../../.github/workflows/c30r.yml) has two branches of work. One rebuilds the 76-page paper with pinned TeX Live packages, checks the stability of the last two passes and compares the PDF byte for byte. The other starts with zero project objects and builds four batches in import order. Only the locked dependencies and checkpoints from the same run pass between jobs.

All four raw Lake logs are retained. The combined build log omits repeated diagnostic blocks for modules built in earlier batches. The driver requires exactly one fresh build of each registered module. The stock Lean kernel replays the proof, checks the supplementary modules and audits declaration dependencies against `propext`, `Classical.choice` and `Quot.sound`. The independent `lean4lean` checker performs full, strict and extended replays. The final job checks the two strict tables byte for byte and reconciles the declaration inventories.

Open [Actions](https://github.com/LeoLam233/einstein-maxwell-black-holes/actions/workflows/c30r.yml) to inspect a run. The `paper-records` and `verified-records` artifacts are retained for 14 days after successful verification. Intermediate checkpoints expire after two days.
