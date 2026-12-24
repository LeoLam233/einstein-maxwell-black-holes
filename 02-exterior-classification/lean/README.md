# Lean 4 proof of the exterior classification

[Paper II](../exterior-classification.pdf) · [Proof guide](PAPER.md) · [Equation index](EQUATIONS.md) · [Declaration index](DECLARATIONS.md) · [Source tree](src/) · [Download](https://github.com/LeoLam233/einstein-maxwell-black-holes/releases/download/exterior-classification-lean-v1.0.0/exterior-classification-lean.tar.gz) · [Checksums](../SHA256SUMS)

## Reading the proof

Theorem 1.2 takes the stationary spacetime, Maxwell field, selected end and spacelike cut as data. It recovers the orbit ends and the geometry on the entire exterior. Both realization theorems return a spacetime and cut satisfying the same end condition.

| Question | Lean source |
| --- | --- |
| What do the Einstein–Maxwell equations and the geometric hypotheses mean here? | [Coordinate equations](src/Main/EINSTEIN_MAXWELL.lean#L50) · [Geometric data](verification/checks/RawCut.lean#L98) |
| How does (iii) enter? | [Compact remainder](verification/checks/Readback.lean#L21) · [Equivalence with representation of the cut ends](src/Main/C30REndDirections.lean#L480) |
| What is classified? | [Statement of the conclusion](src/Main/CLASSIFICATION_TARGET_G_R2.lean#L216) · [Theorem 1.2](src/Main/C30RPaperClassification.lean#L34) |
| Where are the charges and the cases in Corollary 1.3? | [Discriminant](verification/checks/Consequences.lean#L13) · [Different counts at fixed mass](verification/checks/Endpoint.lean#L21) · [One-center coordinates](PAPER.md#corollary-13) |
| Which estimates use one common section? | [End estimates](src/Main/C30RPaperEndEstimates.lean#L21) · [Common geometric data](verification/checks/Joint.lean#L531) |
| Can the input include repeated end charts? | [Reduction](verification/checks/Reduction.lean#L210) · [The result from the original geometric data](verification/checks/Readback.lean#L203) |

The [proof guide](PAPER.md) covers the 27 numbered statements and the intervening arguments. It distinguishes consequences of the classification from statements outside its hypotheses, including the empty-boundary remark and the ambient extensions. The [equation index](EQUATIONS.md) follows all 85 numbered displays.

## Source layout

The [source tree](src/) contains the 12,264 proof modules. The [15 supplementary modules](verification/checks/) include the applications to the original geometric hypotheses. The [index table](verification/paper-index.tsv) links 321 declarations to their source lines.

The files in `src/` have short paths for portable checkouts. Each folder’s `modules.tsv` pairs the Lean import name with the tracked filename. To locate an import, run the following from `02-exterior-classification/lean/`.

```bash
python3 verification/prepare.py --find C30RPaperClassification
```

## Local verification

Use Linux or WSL on a native Linux filesystem with Lean 4.34.1, Git, Python 3.11 or newer, Bash, GNU time and the standard C build tools. Start in `02-exterior-classification/` of a clean checkout or in the extracted release directory. Choose an unused output directory for the records.

```bash
sha256sum --strict --check SHA256SUMS
cd lean
sha256sum --strict --check --status SHA256SUMS
python3 verification/prepare.py
python3 verification/inputs.py
python3 verification/paper_index.py
python3 verification/fetch-locked.py
lake --no-cache exe cache get
python3 verification/inputs.py --externals
bash verification/full-check.sh ../classification-run
```

The [preparation step](verification/prepare.py) creates local hard links in `proof/` under the names used by Lean. Each link and its file in `src/` share the same contents. The [input check](verification/inputs.py) verifies the links, module list, file digests and Lake configuration. If switching revisions replaces a linked file, move the old `proof/` directory aside and repeat the preparation step.

The full check starts with no project objects. It builds the [joint import](src/Main/C30RPublishedAndActualSectionEndAcceptance.lean), runs the stock `leanchecker --fresh --verbose`, checks the supplementary modules and traces the transitive axiom dependencies. It restores the pinned Lean4Lean source locally and runs full, strict and extended replays. The final step compares the index with the new declaration records.

## Reading the results

The reference counts below are for the proof sources identified by the SHA-256 digest of `verification/PROOF-SHA256SUMS`, which covers all project modules, the toolchain file, the Lake configuration and its manifest.

```text
b6d3c5bb5ea71c040cc73ef2a00e56ad534adcf08138dc666f0ce4668e4964bc
```

| Scope | Safe project declarations | Distinct theorem names |
| --- | ---: | ---: |
| Project | 82,338 | 48,582 |
| Project and supplementary modules | 82,595 | 48,761 |

For the classification, the end estimates and the supplementary results, the transitive axiom set is contained in `propext`, `Classical.choice` and `Quot.sound`. The two main theorems use all three. The strict project tables from Lean and Lean4Lean agree byte for byte over 159,482 declarations including dependencies.

The output is under `../classification-run/records/`.

| File | Contents |
| --- | --- |
| `replay-summary.json` | Declaration counts and the SHA-256 digest of the two strict tables |
| `verified-axioms.tsv.gz` · `obligations/additional-trust.tsv` | Transitive axiom sets for the project and the supplementary declarations |
| `P-predecessors.tsv.gz` · `T-predecessors.tsv.gz` | Dependency paths from the classification and the end estimates |
| `obligations/body-only-paths.tsv` | Proof-body paths for the supplementary applications |
| `paper-index.log` | Comparison of the published index with the replay and graph records |

[GitHub Actions](https://github.com/LeoLam233/einstein-maxwell-black-holes/actions/workflows/c30r.yml) runs the same checks with the project build split into four batches. The [workflow](https://github.com/LeoLam233/einstein-maxwell-black-holes/blob/main/.github/workflows/c30r.yml) also checks the published PDF. Completed runs retain `verified-records` and `paper-records` for 14 days.

## Licenses

The original Lean code in [src/](src/) and [verification/](verification/) is licensed under the [MIT License](LICENSE-MIT). Paper II and its TeX source are licensed under [CC BY 4.0](../LICENSE-PAPER). The bundled [Lean4Lean checkout](https://github.com/digama0/lean4lean/tree/0048ed71e784ecb5344de3c056cc415e8564f016) retains its Apache 2.0 license in `verification/checker/LICENSE`. The dependencies retain their own licenses.
