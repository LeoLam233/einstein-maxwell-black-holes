# Uniqueness and classification of smooth stationary Einstein–Maxwell black holes

**Dehao Lin** · School of Physics, Sun Yat-sen University · [ORCID 0009-0001-4551-8490](https://orcid.org/0009-0001-4551-8490)

These two self-contained preprints study four-dimensional, asymptotically flat black hole exteriors. Both assume that the Maxwell field shares the stationary symmetry. Neither assumes analyticity or axial symmetry.

| Paper | Manuscript | Pages | LaTeX |
| --- | --- | ---: | --- |
| I | [Uniqueness of Smooth Stationary Einstein–Maxwell Black Holes with a Connected Bifurcate Horizon](01-exterior-uniqueness/exterior-uniqueness.pdf) | 20 | [.tex](01-exterior-uniqueness/exterior-uniqueness.tex) |
| II | [Classification of Smooth Stationary Einstein–Maxwell Black Holes in Four Dimensions](02-exterior-classification/exterior-classification.pdf) | 76 | [.tex](02-exterior-classification/exterior-classification.tex) |

## Scope

**I. Exterior uniqueness.** Theorem 1.1 treats a connected bifurcation sphere and a maximal Cauchy hypersurface. Under the hypotheses in Section 1, it identifies the full exterior and the Maxwell field with those of a subextremal Kerr–Newman black hole, allowing both electric and magnetic charge.

**II. Exterior classification.** Theorem 1.2 classifies the domain of outer communications of a sufficiently distant timelike tail of a chosen end. Under the hypotheses in Section 1, a single inner end of the stationary orbit space gives a Kerr–Newman exterior, including the extremal case. Several inner ends give a Majumdar–Papapetrou exterior up to a common electromagnetic duality rotation. Section 18 explains how the number of inner ends can differ from the number of connected components of the future horizon.

## Lean verification for Paper II

[Download the frozen Lean source](02-exterior-classification/lean/C30R-Revised-source.tar.gz) · [Browse the proof entry points](02-exterior-classification/lean/) · [SHA-256 checksums](02-exterior-classification/SHA256SUMS) · [Manual verification runs](https://github.com/LeoLam233/einstein-maxwell-black-holes/actions/workflows/c30r.yml)

The formalization covers Theorem 1.2 in both directions and Corollary 1.3. The [equivalence for hypothesis (iii)](02-exterior-classification/lean/preview/proof/C30REndDirections.lean#L480) relates the ends of the original cut to compactness off the specified open tails. The [classification theorem](02-exterior-classification/lean/preview/proof/C30RPaperClassification.lean#L34) uses that equivalence in the forward statement and both converse realizations.

## Relation between the papers

Paper I gives a shorter proof of uniqueness by exploiting the geometry of the bifurcation sphere and the given maximal hypersurface. An auxiliary Maxwell field turns the mass into a limiting electric flux. An area comparison at the sphere and a weighted Bochner identity on the limiting hypersurface yield rigidity.

Paper II assumes neither a bifurcation surface nor a maximal slice. It derives the horizon geometry from the causal boundary and allows degenerate horizons and multiple inner ends. With several inner ends, the flux at infinity controls only the sum of the periods of a closed two-form. The proof encodes these periods in the curvature of a horizontal distribution and uses a spinorial argument to show that each period vanishes.

## Related work

[Stability of subextremal Kerr–Newman black holes](https://github.com/LeoLam233/kerr-newman-stability) studies physical modes, linear stability and nonlinear exterior stability under perturbations of strictly subextremal Kerr–Newman solutions.

## Generative AI use

OpenAI’s GPT-6.3 Astra generated the mathematical content and exposition of both papers.
