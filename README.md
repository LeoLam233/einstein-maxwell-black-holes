# Stationary Einstein–Maxwell black holes

**[Dehao Lin](https://orcid.org/0009-0001-4551-8490)** · School of Physics, Sun Yat-sen University

Which smooth, four-dimensional, asymptotically flat black hole exteriors admit a stationary symmetry preserving the Maxwell field? These two papers study this question without assuming analyticity or axial symmetry.

| Paper | Manuscript | Pages | Source |
| --- | --- | ---: | --- |
| I | [Uniqueness of Smooth Stationary Einstein–Maxwell Black Holes with a Connected Bifurcate Horizon](01-exterior-uniqueness/exterior-uniqueness.pdf) | 20 | [TeX](01-exterior-uniqueness/exterior-uniqueness.tex) |
| II | [Classification of Smooth Stationary Einstein–Maxwell Black Holes in Four Dimensions](02-exterior-classification/exterior-classification.pdf) | 76 | [TeX](02-exterior-classification/exterior-classification.tex) |

## How the papers fit together

**Paper I** gives a self-contained proof of exterior uniqueness with a connected bifurcation sphere and a maximal Cauchy hypersurface. Under the hypotheses of [Theorem 1.1](01-exterior-uniqueness/exterior-uniqueness.tex#L160), the entire exterior is subextremal Kerr–Newman. A second Maxwell field turns mass into a limiting electric flux, and an area comparison at the sphere yields rigidity.

**Paper II** derives the inner boundary geometry from the causal structure. It allows degenerate horizons and assumes neither a bifurcation sphere nor a maximal slice. Under the [hypotheses of Section 1](02-exterior-classification/exterior-classification.tex#L129-L168), the exterior is the domain in two-way communication with a distant timelike tail of the chosen end. The classification depends on the number of inner ends of its stationary orbit space.

| Inner ends | [Theorem 1.2](02-exterior-classification/exterior-classification.tex#L205-L228) |
| --- | --- |
| One | Kerr–Newman, including the extremal case |
| Two or more | Majumdar–Papapetrou with positive masses at distinct centers and one common electromagnetic duality angle |

With several inner ends, the flux at infinity controls only the sum of the periods of a closed two-form. A spinor argument on a horizontally maximal section forces each period to vanish. [Section 18](02-exterior-classification/exterior-classification.tex#L5645) explains how the number of inner ends can differ from the number of components of the future horizon.

## Lean 4 formalization of Paper II

[Proof guide](02-exterior-classification/lean/PAPER.md) · [Equation index](02-exterior-classification/lean/EQUATIONS.md) · [Lean declarations](02-exterior-classification/lean/DECLARATIONS.md) · [Lean source](02-exterior-classification/lean/src/) · [Download](https://github.com/LeoLam233/einstein-maxwell-black-holes/releases/download/exterior-classification-lean-v1.0.0/exterior-classification-lean.tar.gz) · [Verification](02-exterior-classification/lean/README.md#local-verification)

The [classification theorem](02-exterior-classification/lean/src/Main/C30RPaperClassification.lean#L34) proves both the forward direction and realization of every model. A [second theorem](02-exterior-classification/lean/src/Main/C30RPaperEndEstimates.lean#L21) gives the end estimates of Section 13. The [charge calculation](02-exterior-classification/lean/PAPER.md#corollary-13) separates the cases of Corollary 1.3 and gives different center counts at fixed mass.

The [section guide](02-exterior-classification/lean/PAPER.md#further-results) distinguishes the local results verified in Sections 18–19 from the global constructions in the manuscript.

## Related papers

[Stability of subextremal Kerr–Newman black holes](https://github.com/LeoLam233/kerr-newman-stability) studies physical modes, linear stability and nonlinear exterior stability under perturbations of strictly subextremal solutions.

## Authorship and licenses

OpenAI’s GPT-6.3 Astra generated the mathematical content and exposition of both papers.

Paper II and its TeX source are licensed under [CC BY 4.0](02-exterior-classification/LICENSE-PAPER). The original Lean code for Paper II is available under the [MIT License](02-exterior-classification/lean/LICENSE-MIT). The [verification guide](02-exterior-classification/lean/README.md#licenses) identifies the independent checker and its license.
