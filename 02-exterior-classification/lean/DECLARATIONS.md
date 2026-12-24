# Lean declarations by section

[Proof guide](PAPER.md) · [Equations](EQUATIONS.md) · [Source and verification](README.md)

Select a mathematical description to open the declaration at its source line. The [index table](verification/paper-index.tsv) gives each entry’s fully qualified name, Lean source path, tracked file, line, file digest and transitive axiom set.

The last column records paths in the kernel dependency graph. Each step follows a reference in a proof or definition body. The two starting points are the [classification](src/Main/C30RPaperClassification.lean#L34) and the [end estimates](src/Main/C30RPaperEndEstimates.lean#L21). An entry marked **Both** can be reached from either starting point. **Separate** means a project result outside these two dependency closures. **Supplement** denotes a declaration in the 15 additional modules. Separate results are checked in the project replay. Supplementary results are also checked in the extended replay.

The 321 entries comprise 267 theorems, 40 definitions and 14 structures. They provide selected points of entry to the proof. The full inventory is produced by the [verification commands](README.md#local-verification).

[1](#section-1) · [2](#section-2) · [3](#section-3) · [4](#section-4) · [5](#section-5) · [6](#section-6) · [7](#section-7) · [8](#section-8) · [9](#section-9) · [10](#section-10) · [11](#section-11) · [12](#section-12) · [13](#section-13) · [14](#section-14) · [15](#section-15) · [16](#section-16) · [17](#section-17) · [18](#section-18) · [19](#section-19) · [A](#section-a)

## Section 1

[The exterior classification problem](../exterior-classification.tex#L1-L328) · pp. 1–4

| ID | Mathematical content | Kind | Use |
| ---: | --- | --- | --- |
| 001 | [Stationary electrovacuum, cut, global hyperbolicity and nonempty horizon](src/Main/INPUT_FOUNDATION.lean#L233) | Structure | Both |
| 002 | [Classification and both realizations with closed tails](src/SpinGeometry/OriginalPhysicalThePublishedC30RRoot_BothNativeModelRealizations_a4ff406103.lean#L31) | Definition | Classification |
| 003 | [Orbit ends, mass, charges and the two families of exteriors](src/Main/CLASSIFICATION_TARGET_G_R2.lean#L216) | Definition | Classification |
| 004 | [Equivalence of the closed-tail decomposition and the compact remainder](src/SpinGeometry/OriginalClosedPhysicalAFDecompositionExactlyPaysItsCofinalCore.lean#L105) | Theorem | Both |
| 005 | [Classification in the closed-tail formulation](src/Main/C30RPublishedEinsteinMaxwellClassificationOnItsLiteralOriginalClosedAFCuts.lean#L16) | Theorem | Classification |
| 196 | [Source-free field equations](src/Main/INPUT_FOUNDATION.lean#L21) | Definition | Both |
| 197 | [Geometric falloff on a spatial end](src/Main/INPUT_FOUNDATION.lean#L34) | Definition | Both |
| 198 | [End chart on the original cut](src/Main/INPUT_FOUNDATION.lean#L190) | Structure | Both |
| 199 | [Exterior defined by two-way chronological communication](src/Main/CAUSAL.lean#L70) | Definition | Both |
| 200 | [Global hyperbolicity on the exterior](src/Main/INPUT_FOUNDATION.lean#L72) | Definition | Both |
| 201 | [Embedded acausal spacelike cut](src/Main/PHYSICAL_GEOMETRY.lean#L55) | Structure | Both |
| 202 | [Topological ends by components outside compact sets](src/Main/INPUT_FOUNDATION.lean#L116) | Structure | Both |
| 203 | [Inner ends of the stationary orbit space](src/Main/INPUT_FOUNDATION.lean#L128) | Definition | Classification |
| 204 | [Literal geometric input including the open tails](verification/checks/RawCut.lean#L98) | Structure | Supplement |
| 205 | [Data preserved under reduction of the end list](verification/checks/Reduction.lean#L202) | Definition | Supplement |
| 206 | [Reduction of a possibly redundant family of end charts](verification/checks/Reduction.lean#L210) | Theorem | Supplement |
| 207 | [Open tails and compact remainder in the ambient closure](verification/checks/Readback.lean#L22) | Definition | Supplement |
| 208 | [Literal form of the compact remainder](verification/checks/Readback.lean#L27) | Theorem | Supplement |
| 209 | [Compactness for every later choice of radii](verification/checks/Readback.lean#L40) | Theorem | Supplement |
| 210 | [Representation of every end of the original cut](src/Main/C30REndDirections.lean#L133) | Definition | Both |
| 211 | [Equivalence of end representation and the compact remainder](src/Main/C30REndDirections.lean#L480) | Theorem | Both |
| 212 | [Four equivalent versions of the end condition](verification/checks/Readback.lean#L30) | Theorem | Supplement |
| 213 | [Invariance of the exterior under a later radial cutoff](src/Exterior/ORIGINAL_ACTUAL_TAIL_R2.lean#L223) | Theorem | Separate |
| 214 | [Past and future of the tail from one stationary line](src/Exterior/ORIGINAL_ACTUAL_TAIL_R2.lean#L74) | Theorem | Both |
| 215 | [Causal convexity by push-up](src/Exterior/SET_GEOMETRY_R2.lean#L252) | Theorem | Separate |
| 216 | [Exterior classification and both families of realizations](src/Main/C30RPaperClassification.lean#L34) | Theorem | Classification root |
| 217 | [Forward statement with the end count and physical fields displayed](verification/checks/Readback.lean#L50) | Theorem | Supplement |
| 218 | [Realizations followed by recovery of the end count](verification/checks/Readback.lean#L89) | Theorem | Supplement |
| 219 | [Classification and estimates from the literal geometric data](verification/checks/Readback.lean#L203) | Theorem | Supplement |
| 220 | [Classification, discriminant, unique count and end estimates](verification/checks/Readback.lean#L65) | Theorem | Supplement |
| 221 | [Electric and magnetic fluxes on the original spheres](src/Main/CLASSIFICATION_TARGET_G_R2.lean#L178) | Definition | Classification |
| 222 | [Mass and time scale from the rest-frame expansion](src/Main/CLASSIFICATION_TARGET_G_R2.lean#L198) | Definition | Classification |
| 223 | [Admissible Kerr–Newman parameters](src/Main/MODEL_FOUNDATION_R3.lean#L17) | Structure | Classification |
| 224 | [Matching of the stationary field, metric and Maxwell field in the Kerr–Newman family](src/Main/MODEL_FOUNDATION_R3.lean#L320) | Definition | Classification |
| 225 | [Degeneracy at the Kerr–Newman horizon](src/Main/CLASSIFICATION_TARGET_G_R2.lean#L99) | Definition | Classification |
| 226 | [Angular momentum from the stationary model slices](src/Main/CLASSIFICATION_TARGET_G_R2.lean#L64) | Definition | Classification |
| 227 | [Positive masses and distinct centers](src/Main/MODEL_FOUNDATION_R3.lean#L93) | Structure | Classification |
| 228 | [Metric and field with one common angle in the multicenter family](src/Main/MODEL_FOUNDATION_R3.lean#L237) | Definition | Classification |
| 229 | [Charges on the physical small spheres](src/Main/CLASSIFICATION_TARGET_G_R2.lean#L168) | Definition | Classification |
| 230 | [Degeneracy of every multicenter horizon](src/Main/CLASSIFICATION_TARGET_G_R2.lean#L131) | Definition | Classification |
| 231 | [Discriminant, charges and case split](verification/checks/Consequences.lean#L19) | Definition | Supplement |
| 232 | [Derivation of the case split from the classification](verification/checks/Consequences.lean#L38) | Theorem | Supplement |
| 233 | [Distinct centers with prescribed total mass](verification/checks/Consequences.lean#L80) | Theorem | Supplement |
| 234 | [Realizations at fixed mass for every count of at least two](verification/checks/Endpoint.lean#L21) | Theorem | Supplement |
| 235 | [Realizations with two and three centers at the same mass](verification/checks/Endpoint.lean#L31) | Theorem | Supplement |
| 236 | [Uniqueness of the count for one exterior](verification/checks/Unique.lean#L24) | Theorem | Supplement |
| 237 | [Invariance of the squared charge under orientation change](verification/checks/Unique.lean#L89) | Theorem | Supplement |
| 238 | [Uniqueness of time normalization](verification/checks/Unique.lean#L32) | Theorem | Supplement |
| 239 | [Uniqueness of the spin given matching, mass and squared charge](verification/checks/Spin.lean#L110) | Theorem | Supplement |
| 297 | [Closed-tail decomposition and compactness at the inner coordinate boundary](verification/checks/ClosedEnds.lean#L20) | Theorem | Supplement |
| 298 | [Independent verification of the topological end criterion](verification/checks/EndDirections.lean#L404) | Theorem | Supplement |
| 299 | [A path with bounded speed starting sufficiently far out stays in the tail](verification/checks/Intrinsic.lean#L524) | Theorem | Supplement |
| 300 | [Recovery of classification and end estimates from representation of the cut ends](verification/checks/EndApplication.lean#L41) | Theorem | Supplement |

## Section 2

[Normalization at an asymptotically flat end](../exterior-classification.tex#L329-L600) · pp. 4–8

| ID | Mathematical content | Kind | Use |
| ---: | --- | --- | --- |
| 006 | [Killing field limit with second derivative bounds](src/Normalization/ORIGINAL_KILLING_FULL_O2_R2.lean#L19) | Theorem | Both |
| 007 | [Dichotomy between a uniform timelike margin and a null limit](src/Normalization/ACTUAL_NULL_OR_TIMELIKE_ORIGINAL_R3.lean#L54) | Theorem | Both |
| 008 | [Exclusion of the null limit by circulation on a common plane](src/Normalization/ACTUAL_EVENTUAL_STRICT_TIMELIKE_FROM_STOKES_R7.lean#L25) | Theorem | Both |
| 009 | [Uniform timelike margin at the chosen end](src/Normalization/ACTUAL_EVENTUAL_STRICT_TIMELIKE_FROM_STOKES_R7.lean#L106) | Theorem | Both |
| 240 | [Pointwise Killing transport estimates](src/Normalization/GLOBAL_KID_ACTUAL_POINT_TRANSPORT_R15.lean#L23) | Theorem | Both |
| 301 | [One-dimensional square-root gradient estimate from a second derivative bound](src/Normalization/POSITIVE_LAPSE_TAYLOR_R5.lean#L47) | Theorem | Both |
| 302 | [Exact transverse derivative of the planar twist component](src/Normalization/ACTUAL_TRANSVERSE_VERTICAL_PRICE_IDENTITY_R3.lean#L42) | Theorem | Both |
| 303 | [Square-integral estimates for the Maxwell pair on the same plane](src/Normalization/SAME_PLANE_POSITIVE_LAPSE_L2_ROWS.lean#L32) | Theorem | Both |

## Section 3

[Finite area flux and regularity of the horizon sheets](../exterior-classification.tex#L601-L979) · pp. 8–13

| ID | Mathematical content | Kind | Use |
| ---: | --- | --- | --- |
| 010 | [Simple connectivity of the exterior](src/Exterior/ACTUAL_SIMPLY_CONNECTED_R2.lean#L91) | Theorem | Both |
| 011 | [Test flux between zero and the area of the translated sphere](src/NullGeometry/ACTUAL_FINITE_DISTRIBUTION_CAP.lean#L26) | Theorem | Both |
| 012 | [Area bound in the limit of the translated spheres](src/NullGeometry/ACTUAL_LIMIT_DISTRIBUTION_CAP.lean#L20) | Theorem | Both |
| 013 | [Stationarity of the limiting distribution](src/NullArea/AREA_ACTUAL_DISTRIBUTION_STATIONARY.lean#L25) | Theorem | Both |
| 014 | [Recurrence on its support](src/NullGeometry/ACTUAL_RECURRENT_HORIZON_R2.lean#L21) | Theorem | Both |
| 015 | [Growth of the differential along a returning sequence](src/NullGeometry/ACTUAL_NULL_AREA_ESCAPING_RETURN_R8.lean#L20) | Theorem | Both |
| 016 | [Vanishing of the limiting test distribution](src/NullGeometry/ACTUAL_NULL_AREA_DISTRIBUTION_ZERO.lean#L20) | Theorem | Both |
| 017 | [Future horizon chart with vanishing distribution](src/NullGeometry/ACTUAL_HORIZON_BOTH_ZERO_BOXES_FROM_ORIGINAL_INPUT_R3.lean#L22) | Theorem | Both |
| 018 | [Nullity, total geodesy and both electromagnetic traces](src/NullGeometry/ACTUAL_HORIZON_BOTH_SMOOTH_PHYSICAL_RIGIDITY_FROM_ORIGINAL_INPUT.lean#L23) | Definition | Both |
| 019 | [Smoothness and rigidity on the visible future sheet](src/NullGeometry/ACTUAL_HORIZON_BOTH_SMOOTH_PHYSICAL_RIGIDITY_FROM_ORIGINAL_INPUT.lean#L55) | Theorem | Both |
| 020 | [The corresponding past sheet by time reversal](src/NullGeometry/ACTUAL_HORIZON_BOTH_SMOOTH_PHYSICAL_RIGIDITY_FROM_ORIGINAL_INPUT.lean#L63) | Theorem | Both |
| 021 | [Uniqueness of the distinguished orbit end](src/Exterior/ACTUAL_DISTINGUISHED_ORBIT_END_UNIQUE.lean#L36) | Theorem | Separate |
| 022 | [Path connectedness of the domain of outer communications](src/Exterior/ORIGINAL_ACTUAL_TAIL_R2.lean#L239) | Theorem | Both |
| 023 | [Openness of that domain](src/Exterior/ACTUAL_PROPER_FREE_ACTION_R2.lean#L59) | Theorem | Both |
| 241 | [Properness of the orbit action](src/Exterior/ACTUAL_PROPER_FREE_ACTION_R2.lean#L112) | Theorem | Both |
| 242 | [Freeness of the stationary action](src/Exterior/ACTUAL_PROPER_FREE_ACTION_R2.lean#L157) | Theorem | Both |

## Section 4

[Exterior wedges at the intersection of the horizons](../exterior-classification.tex#L980-L1099) · pp. 13–14

| ID | Mathematical content | Kind | Use |
| ---: | --- | --- | --- |
| 024 | [Opposite exterior quadrants at a corner](src/Horizons/ACTUAL_CORNER_ORIGINAL_TWO_QUADRANTS_EXACT_BRANCH_GERMS_R2.lean#L17) | Theorem | Both |
| 025 | [At most two exterior side labels over a point](src/Horizons/ACTUAL_SEPARATED_ACTUAL_PROJECTION_SURJECTIVE_TWO_FIBER.lean#L40) | Theorem | Both |
| 026 | [Local compact bounds for the inverse images of the side projection](src/Horizons/ACTUAL_SEPARATED_ACTUAL_ALL_CLOSURE_PHYSICAL_BUFFER_R4.lean#L13) | Theorem | Both |
| 027 | [Properness of the separated projection](src/Horizons/ACTUAL_SEPARATED_ACTUAL_PROJECTION_COMPACT_PREIMAGE_R5.lean#L12) | Theorem | Both |
| 243 | [Smooth dependence of the graph Hessian on its first jet](src/Horizons/ACTUAL_CORNER_PHYSICAL_HESSIAN_SMOOTH_JET_RHS_R4.lean#L18) | Theorem | Both |
| 244 | [Hessian estimate for the difference of two sheets](src/Models/WEDGE_TRUE_GAP_PRICE_R3.lean#L79) | Theorem | Both |
| 245 | [Taylor remainder for a positive gap on a segment](src/Horizons/ACTUAL_CORNER_GAP_TAYLOR_FROM_HESSIAN_R3.lean#L13) | Theorem | Separate |

## Section 5

[Excluding additional initial ends from the exterior](../exterior-classification.tex#L1100-L1390) · pp. 14–18

| ID | Mathematical content | Kind | Use |
| ---: | --- | --- | --- |
| 028 | [Finite projected area on other ends for a chosen label](src/OtherEnds/H-R/ACTUAL_ORIGINAL_FINITE_SITES_SAME_PROJ_AREA.lean#L21) | Theorem | Separate |
| 029 | [Eventual containment of the selected tail in one marked end](src/OtherEnds/S-Z/ACTUAL_SELECTED_FITS_ORIGINAL_FINITE_SITE_R4.lean#L17) | Theorem | Both |
| 030 | [Compactness after truncation given exclusion of the other ends](src/OtherEnds/S-Z/ACTUAL_TRUNCATED_SEPARATED_CUT_COMPACT_FROM_FINITE_CORE.lean#L16) | Theorem | Both |
| 031 | [Disjoint decomposition into the compact remainder and open tails](src/OtherEnds/H-R/ACTUAL_ORIGINAL_CO_FINAL_CORE_EQUIV_EXACT_COVER.lean#L15) | Theorem | Both |
| 032 | [Projected area bound for a fixed component and sphere](src/OtherEnds/H-R/ACTUAL_ORIGINAL_COMPONENT_FINITE_PROJECTED_AREA_COFINAL_R4.lean#L23) | Theorem | Both |
| 033 | [Radius bound on every other end by exclusion of merging directions](src/OtherEnds/A-G/ACTUAL_EVERY_ACTUAL_SITE_DISJOINT_RADIAL_BOUND_FROM_RAW_H_cbe1c1237a.lean#L14) | Theorem | Both |
| 034 | [Combination of the radius bounds with the original compact remainder](src/OtherEnds/A-G/ACTUAL_DISJOINT_ORIGINAL_END_RADIAL_THE_GENUINE_TRUNCATABLE_CORE_4600643cbd.lean#L21) | Theorem | Both |
| 035 | [Compact truncations retaining the separated edge](src/SectionEstimates/S1_ACTUAL_THE_GENUINE_TRUNCATED_OLD_LOCAL_LABELLED_CLOSURE_R2_e781796fb8.lean#L17) | Theorem | Both |
| 036 | [Ambient closedness of sufficiently late closed tails](src/OtherEnds/S-Z/ACTUAL_SELECTED_CLOSED_TAIL_AMBIENT_R3.lean#L20) | Theorem | Both |
| 037 | [Escape of the selected coordinates from ambient compact sets](src/OtherEnds/S-Z/ACTUAL_SELECTED_ESCAPES_AMBIENT_COMPACT_R3.lean#L15) | Theorem | Both |
| 038 | [Cofinality of the selected and marked tails](src/OtherEnds/S-Z/ACTUAL_SELECTED_MATCHES_FINITE_SITE_COFINALLY_R4.lean#L20) | Theorem | Both |
| 246 | [Normal derivative bound given the Weingarten identity](src/OtherEnds/A-G/ACTUAL_CARTESIAN_NORMAL_DERIVATIVE_PRICE_R2.lean#L14) | Theorem | Separate |

## Section 6

[Compact invariant sets of null generators](../exterior-classification.tex#L1391-L1567) · pp. 18–20

| ID | Mathematical content | Kind | Use |
| ---: | --- | --- | --- |
| 039 | [Exclusion of a compact invariant family of normalized null directions](src/OtherEnds/H-R/ACTUAL_NO_NONEMPTY_RAW_ORIGINAL_SELECTED_LABELLED_OLD_CUT_R7_7b1e2840fd.lean#L16) | Theorem | Both |
| 040 | [A complete trapped orbit would give a compact invariant set](src/OtherEnds/A-G/ACTUAL_A_SINGLE_ORIGINAL_COMPACT_SEPARATED_OLD_CUT_R7_37ed7598ad.lean#L17) | Theorem | Both |
| 041 | [Exclusion of trapping on the two ordinary sheets](src/OtherEnds/A-G/ACTUAL_BOTH_GENUINE_ORDINARY_HORIZON_WIDENING_INTERFACE_R7_44109e0157.lean#L17) | Theorem | Both |

## Section 7

[A smooth spacelike cut from the closure hypothesis](../exterior-classification.tex#L1568-L1876) · pp. 20–24

| ID | Mathematical content | Kind | Use |
| ---: | --- | --- | --- |
| 042 | [First time coordinate and vertical lines from the marked cut](src/SectionEstimates/S1_ACTUAL_FROM_THE_C30_R_MARKED_ANY_ORBIT_ASSUMPTION_R2_f4587b480e.lean#L23) | Theorem | Both |
| 043 | [Conditions on the smooth acausal section and its finite edge](src/SectionEstimates/S1_ACTUAL_THE_ORIGINAL_C30_R_COMPACT_ITS_TRUE_FINITE_LABELS_R20_b23aa9a8ad.lean#L29) | Definition | Both |
| 044 | [Construction of the section from the original cut](src/SectionEstimates/S1_ACTUAL_THE_ORIGINAL_C30_R_COMPACT_ITS_TRUE_FINITE_LABELS_R20_b23aa9a8ad.lean#L57) | Theorem | Both |
| 247 | [Smooth temporal function on the thickening with both prescribed signs](src/SectionEstimates/S1_ACTUAL_COMPACT_SEPARATED_PATH_R_LOCAL_TEMPORAL_FUNCTION_R5_32841d4009.lean#L19) | Theorem | Separate |
| 248 | [Two signs for the temporal function used in the weak graph](src/SectionEstimates/S1_ACTUAL_CANONICAL_WEAK_LABELLED_ITS_OWN_TEMPORAL_FUNCTION_R5_f33817fbb6.lean#L21) | Theorem | Separate |

## Section 8

[The stationary quotient and all its inner ends](../exterior-classification.tex#L1877-L2488) · pp. 24–32

| ID | Mathematical content | Kind | Use |
| ---: | --- | --- | --- |
| 045 | [Proper projection, mixed edge and coorientation of the degree section](src/OtherEnds/A-G/ACTUAL_C30_R_THE_ONE_SECTION_FROM_ENTIRE_MIXED_FINITE_EDGE_R2_882d9b7e5b.lean#L20) | Structure | Both |
| 046 | [First covering of the stationary quotient](src/OtherEnds/A-G/ACTUAL_C30_R_EVERY_ORIGINAL_AT_ITS_OWN_TARGET_TEST_R2_9f3ab23e80.lean#L88) | Theorem | Both |
| 047 | [Surjection from edge components onto inner ends](src/Ends/A-G/AngularPhysicalRoot.lean#L17) | Theorem | Separate |
| 048 | [A common injective parametrization and unique preimages off the core](src/Ends/A-G/TheBareOriginalC30RSpacetimeHasIts_HaveExactlyOneTotalBranchR3_8cadd0840f.lean#L18) | Theorem | Separate |
| 049 | [Radial jets of the periodic Gaussian null equations at all orders](src/Models/CORNER_GNC_ACTUAL_ORIGINAL_PERIODIC_ALL_RADIAL_JETS_R2.lean#L13) | Theorem | Both |
| 050 | [Collars, relative homology and spherical angular sections](src/SpinGeometry/OriginalPhysicalTheSameMatched_MarkedOldCutoffAndRawSphere_af21dd74f3.lean#L26) | Theorem | Both |
| 051 | [Mixed Ricci curvature and the exterior derivative of the normal connection](src/Ends/S-Z/TheTrueMixedRicciTraceOnTheWhole_ChangingAffineChartsR2_3126399b74.lean#L37) | Theorem | Both |
| 052 | [Normal connection identity from the two Maxwell traces](src/Ends/H-R/TheRealMixedEinsteinMaxwell_SameSignedGaussianSourceR4_fe4eb4f744.lean#L56) | Theorem | Both |
| 053 | [Radial equations in Gaussian coordinates on the ordinary sheet](src/Ends/A-G/EveryOriginalOrdinaryAngular_AndEitherSurfaceGravityR2_ca6be998a1.lean#L29) | Theorem | Both |
| 054 | [Joint induction for the metric and electromagnetic jets](src/Models/CORNER_GNC_ACTUAL_ORIGINAL_ALL_PERIODIC_JETS_STEP_R4.lean#L29) | Theorem | Both |
| 055 | [Radial and angular Einstein equations including zero surface gravity](src/Models/CORNER_GNC_ACTUAL_ORIGINAL_EINSTEIN_METRIC_ADVANCE_R3.lean#L27) | Theorem | Both |
| 056 | [Periodicity and the two Hodge eigenspaces in the Maxwell induction](src/Models/CORNER_GNC_ACTUAL_PERIODIC_MAXWELL_FIRST_UNKNOWN_R2.lean#L65) | Theorem | Both |
| 057 | [Interior, boundary and far end data for the signed degree](src/OtherEnds/A-G/ACTUAL_C30_R_THE_ONE_SECTION_FROM_ENTIRE_MIXED_FINITE_EDGE_R2_882d9b7e5b.lean#L49) | Theorem | Both |
| 058 | [Every exterior orbit meets the cooriented section](src/OtherEnds/A-G/ACTUAL_C30_R_EVERY_ORIGINAL_AT_ITS_OWN_TARGET_TEST_R2_9f3ab23e80.lean#L44) | Theorem | Both |
| 059 | [Injectivity on a common domain of the reference charts](src/Ends/H-R/TheOrdinaryAndWhollyReachedOriginal_OfTheirOwnMarkedSectionR3_d52c500c06.lean#L17) | Theorem | Both |
| 060 | [Positive degree and reference charts at a corner](src/Ends/A-G/AFullyReachedComponentOfTheOriginal_AndMarkedSectionGermR4_2b5cb92b58.lean#L23) | Theorem | Both |
| 249 | [Smooth time integral on a locally uniform interval](src/Ends/S-Z/SmoothWholeClock.lean#L13) | Theorem | Both |
| 250 | [Continuation of the two fields on a missing arm](src/Ends/S-Z/TheSmoothCornerAtEveryMissing_PeriodInOneNativeChartR7_1c5a6327ae.lean#L69) | Theorem | Both |
| 251 | [Stationary normal action on the chosen arm](src/Ends/S-Z/TheVerySameNamedSignedArmOfTheMarked_CovarianceHypothesisR3_4ae452bbb5.lean#L17) | Theorem | Separate |

## Section 9

[Horizon models and a common stationary time](../exterior-classification.tex#L2489-L2953) · pp. 32–38

| ID | Mathematical content | Kind | Use |
| ---: | --- | --- | --- |
| 061 | [Harmonic end chart and ADM sphere integrals](src/RestHarmonic/ActualOriginalPhysicalEndReceipt.lean#L20) | Structure | Both |
| 062 | [Rest frame and potentials with a common orientation](src/MaximalSections/A-G/TheActualADMReceiptAndNativeHarmonic_CanonicalErnstTripleR2_620702ea62.lean#L197) | Theorem | Both |
| 063 | [Invariant positive density on a periodic horizon section](src/MaximalSections/H-R/TheOneOriginalAngularActionAverages_ChargedHorizonOrItsMeasureR2_25d95c82d8.lean#L28) | Theorem | Both |
| 064 | [Vanishing of the weighted shear and Maxwell remainders](src/Ends/A-G/TheActualCountedDegenerateEinstein_OnItsOwnCompactAngleR2_beb4d0a3ad.lean#L29) | Theorem | Both |
| 065 | [A common time coordinate and the end charts](src/MaximalSections/A-G/TheBareOriginalExteriorOwnsItsActual_SameFourPhysicalRimPacketsR8_217c84ed7f.lean#L73) | Theorem | Separate |
| 066 | [Gluing the inner time coordinates to the Cartesian end](src/MaximalSections/A-G/TheBareOriginalExteriorOwnsItsActual_SameFourPhysicalRimPacketsR8_217c84ed7f.lean#L55) | Theorem | Both |
| 252 | [Screen equations from the electrovacuum equations](src/Elliptic/DEGENERATE_END_ACTUAL_NH_SAME_ELECTROVAC_SCREEN_EQUATIONS_R4.lean#L17) | Theorem | Both |
| 253 | [Radial scaling in the near-horizon limit](src/Ends/S-Z/TheTrueDegenerateGaussianMetricAnd_WordAtAllMaterialTimesR4_2147458667.lean#L43) | Definition | Both |
| 304 | [Scaled annular Schauder estimate at the center](src/RestHarmonic/ActualAnnularCenteredSchauder.lean#L74) | Theorem | Both |

## Section 10

[Local stationary transformations and their periods](../exterior-classification.tex#L2954-L3161) · pp. 38–40

| ID | Mathematical content | Kind | Use |
| ---: | --- | --- | --- |
| 067 | [Normalized electromagnetic and twist potentials](src/Integration/StationaryActualFullyNormalizedErnst.lean#L18) | Structure | Both |
| 068 | [Existence of the normalized potentials](src/Integration/StationaryActualFullyNormalizedErnst.lean#L46) | Theorem | Both |
| 069 | [Local primitives and transformations from the exterior data](src/Integration/StationaryActualLocalActionFromPhysicalInput.lean#L72) | Theorem | Separate |
| 070 | [Transformation of the normalized potentials in each flow box](src/Integration/StationaryActualFullyNormalizedErnst.lean#L68) | Theorem | Both |
| 071 | [Parameter family on the regular set with fixed local primitives](src/Integration/StationaryActualLocalActionFromPhysicalInput.lean#L35) | Structure | Both |
| 072 | [Transformed Einstein and Maxwell equations and potential contractions](src/Integration/StationaryActualLocalPhysicalOutput.lean#L34) | Definition | Both |
| 073 | [Ricci variation for the local transformation](src/Integration/StationaryRicciVariation.lean#L113) | Theorem | Separate |
| 074 | [Local action in an affine coordinate box](src/Integration/StationaryActualLocalActionFromPhysicalInput.lean#L53) | Theorem | Both |
| 075 | [Trace contraction in the rank-one variation](src/Integration/StationaryRicciVariation.lean#L88) | Theorem | Both |
| 076 | [Divergence cancellation and the mixed exterior derivative](src/Integration/StationaryRicciVariation.lean#L60) | Theorem | Both |
| 254 | [Local cover for primitives](src/Elliptic/GLOBAL_PRIMITIVE_GERMS_R3.lean#L15) | Structure | Both |

## Section 11

[Horizontal geometry and the contact inequality](../exterior-classification.tex#L3162-L3522) · pp. 40–45

| ID | Mathematical content | Kind | Use |
| ---: | --- | --- | --- |
| 077 | [Contact condition in terms of the graph cone](src/Horizontal/ContactPressure.lean#L53) | Theorem | Both |
| 078 | [Passage of the cone bound to a parameter limit](src/Horizontal/ContactPressure.lean#L79) | Theorem | Both |
| 079 | [Positivity of the quadratic form at contact](src/Elliptic/HORIZONTAL_CONTACT_ELIMINATION_R2.lean#L69) | Theorem | Both |
| 080 | [Quadratic divergence bound near a contact point](src/Elliptic/HORIZONTAL_CONTACT_DQ_ACTUAL_BOUND_R5.lean#L54) | Theorem | Both |
| 081 | [Contact on a neighborhood in a physical chart](src/Elliptic/HORIZONTAL_CONTACT_FROM_SAME_PHYSICAL_IDENTITIES_R2.lean#L14) | Theorem | Both |
| 082 | [Dichotomy for a continuous nonnegative gap on a connected set](src/Elliptic/HORIZONTAL_CONTACT_GLOBAL_FROM_PHYSICAL_CHARTS_R4.lean#L41) | Theorem | Separate |
| 083 | [Local vanishing of the gap from the differential inequality](src/Elliptic/HORIZONTAL_CONTACT_ACTUAL_STRONG_MINIMUM_R3.lean#L13) | Theorem | Both |
| 255 | [Magnetic field and curvature identity in a positive frame](src/Forward/KN_ACTUAL_THE_ORIENTED_HORIZONTAL_ELECTROVAC_SOURCE_ROOM_M101_1c2bb809a2.lean#L32) | Theorem | Both |
| 256 | [Differential identities from the magnetic field and curvature relation](src/Elliptic/HORIZONTAL_CONTACT_SLOT_R3.lean#L27) | Theorem | Both |
| 257 | [Contact flux in frame components](src/Elliptic/HORIZONTAL_CONTACT_SLOT_R3.lean#L70) | Theorem | Both |
| 258 | [Horizontal bracket term in the Gauss relation](src/Elliptic/HORIZONTAL_GAUSS_CONTORSION_R2.lean#L42) | Theorem | Both |
| 259 | [Scalar curvature from the horizontal Gauss identity](src/Elliptic/HORIZONTAL_GAUSS_CONTORSION_R2.lean#L49) | Theorem | Both |
| 260 | [Lapse derivative in a horizontal frame](src/Elliptic/HORIZONTAL_CONTACT_SLOT_R3.lean#L48) | Theorem | Separate |
| 261 | [Intrinsic Maxwell divergence from a closed two-form](src/Integration/PairedFluxActualHorizontalSameDivergence.lean#L49) | Theorem | Separate |

## Section 12

[Maximal graphs on an exhaustion](../exterior-classification.tex#L3523-L4070) · pp. 45–52

| ID | Mathematical content | Kind | Use |
| ---: | --- | --- | --- |
| 084 | [Height and angular data for the original graph](src/SpinGeometry/ActualOriginalAngularManifoldThroughTheSameOldAndPositiveBooks.lean#L26) | Theorem | Both |
| 085 | [Inner end traces of the original untruncated graph](src/SpinGeometry/ActualOriginalAngularManifoldThroughTheSameOldAndPositiveBooks.lean#L568) | Theorem | Both |
| 086 | [The original graph and the positive parameter family with one time normalization](src/SpinGeometry/ActualOriginalAngularManifoldThroughTheSameOldAndPositiveBooks.lean#L1053) | Theorem | Both |
| 087 | [Openness for the residual on the compact base](src/MaximalSections/H-R/HorizontalTrueOpenBranchR3.lean#L38) | Theorem | Both |
| 088 | [Invariance of maximality under the ambient isometry](src/SpinGeometry/OriginalMaximalGaugeUnderTrueAmbientRechartR2.lean#L55) | Theorem | Both |
| 262 | [Uniform angle bound on the compact filling](src/SectionEstimates/GRAPH_ACTUAL_A_COMPACT_MAXIMAL_THREE_DIRECTION_MAXIMUM_R4_5593135d23.lean#L143) | Theorem | Separate |
| 263 | [Estimate at a maximum of the weighted angle](src/SectionEstimates/GRAPH_ACTUAL_A_COMPACT_MAXIMAL_THREE_DIRECTION_MAXIMUM_R4_5593135d23.lean#L86) | Theorem | Both |
| 264 | [Choice of exponent in the weighted angle estimate](src/Elliptic/WEIGHTED_ANGLE_R4.lean#L54) | Theorem | Both |
| 265 | [Positive maximal section from compactness on the filled graphs](src/MaximalSections/A-G/TheOriginalFillingLimitsGiveOneActualMaximalSectionR3.lean#L40) | Theorem | Separate |
| 266 | [Smooth maximal limit on a receding collar](src/EndEstimates/TheUncutRecedingOriginalPositiveEnd_OneScaleAndAllMovingJets_543fa6153e.lean#L42) | Theorem | Separate |
| 267 | [Flux barriers for the two inner models](verification/checks/Barriers.lean#L57) | Theorem | Supplement |
| 268 | [Margin in the temporal barrier](verification/checks/Barriers.lean#L105) | Theorem | Supplement |

## Section 13

[Construction of the horizontally maximal section](../exterior-classification.tex#L4071-L4551) · pp. 52–57

| ID | Mathematical content | Kind | Use |
| ---: | --- | --- | --- |
| 089 | [Positive lapse and the mass bound at parameter zero](src/Horizontal/PhysicalExhaustion.lean#L51) | Definition | Both |
| 090 | [Exclusion of an exterior with no inner ends under the horizon hypothesis](src/RestHarmonic/ActualNativeADMBookExcludesZeroEnds.lean#L20) | Theorem | Both |
| 091 | [Mass positivity from the original maximal graph and an inner end](src/SpinGeometry/OriginalPhysicalTheSameOldJacobi_InnerCutoffEnergyR3_9628c87f2c.lean#L22) | Theorem | Both |
| 092 | [Positive denominators throughout the parameter interval](src/SpinGeometry/OriginalPhysicalTheMeasuredOldGraph_NoExtraHorizonOrObserverR2_bb9c127fb6.lean#L23) | Theorem | Both |
| 093 | [Angle bounds on compact sets from boundary control](src/EndEstimates/OnOneOriginalCompactTheActualContact_AllTheWayToParameterZero_6ef9ab1df3.lean#L27) | Theorem | Separate |
| 094 | [The untruncated graph and inner traces in normalized time](src/Ends/S-Z/Tod6_C30_RTod6_The_Original_Compact_Its_True_Inner_Lapse_Traces_fabe983633.lean#L23) | Theorem | Separate |
| 095 | [Shared geometric data for the two sections](src/SpinGeometry/OriginalPhysicalTheSameGaussSpin_RosterAndBothNativeHeightsR2_33a8f33f03.lean#L27) | Definition | Both |
| 096 | [Existence of common data from the closed-tail hypothesis](src/SpinGeometry/OriginalPhysicalTheSameGaussSpin_RosterAndBothNativeHeightsR2_33a8f33f03.lean#L167) | Theorem | Both |
| 097 | [Finite face traces and directions of reflected fields](src/EndEstimates/OneOriginalAttachedFiniteBoundaryHas_DirectionsOnTheVerySameAtlas_8bc2717a1a.lean#L21) | Definition | End estimates |
| 098 | [Both lapse functions and all derivative bounds on a degenerate cylinder](src/EndEstimates/TheTwoOriginalLapsesTheActualCharged_OnePhysicalEndMeasurement_f50b5cdbaa.lean#L25) | Definition | End estimates |
| 099 | [Newton coefficient and remainders in the chosen harmonic chart](src/MaximalSections/S-Z/TheSameGivenGaussSpinFieldsAnd_TheCompleteOriginalOuterData_70497c1061.lean#L52) | Definition | Both |
| 100 | [Outer estimates on the same graph](src/MaximalSections/S-Z/TheSameGivenGaussSpinFieldsAnd_TheCompleteOriginalOuterData_70497c1061.lean#L26) | Definition | Both |
| 101 | [End estimates for a given solution and its fixed markings](src/EndEstimates/TheOriginalExteriorMeetsAllItsFinite_SameUncutHorizontalSection_9ef45b25a6.lean#L183) | Theorem | End estimates |
| 102 | [End estimates obtained directly from the original closed-tail data](src/EndEstimates/TheOriginalExteriorMeetsAllItsFinite_SameUncutHorizontalSection_9ef45b25a6.lean#L329) | Theorem | End estimates |
| 103 | [Stationary and angular charts at an individual transition point](src/MaximalSections/A-G/EachRealClosedPhysicalShoulderHasIts_TrueEndAngularReceivingChart_871bf33743.lean#L24) | Theorem | Separate |
| 104 | [A common stationary chart for two adjacent physical patches](src/MaximalSections/A-G/EachRealClosedPhysicalShoulderHasIts_EndAngularReceivingChartR6_187da38408.lean#L23) | Theorem | Both |
| 105 | [Matching the transition point to its angular label](src/MaximalSections/A-G/EachRealClosedPhysicalShoulderHasIts_EndAngularReceivingChartR6_187da38408.lean#L46) | Theorem | Both |
| 106 | [Velocity in a logarithmic annulus of the original end](src/MaximalSections/H-R/TheOneTrueFarHeadAndEachOriginal_ForTheWholePositiveFamilyR2_fe63b5dbea.lean#L27) | Theorem | Both |
| 107 | [Transition regions of one truncation](src/MaximalSections/S-Z/TheSameCofinalFourTypePhysical_OnItsActualParameterBandR3_7f9f9764ca.lean#L32) | Theorem | Both |
| 108 | [Continuation across a positive parameter interval](src/SpinGeometry/OriginalPhysicalTheActualUnit_SameOriginalCofinalDoublesR4_c7df553da4.lean#L485) | Theorem | Both |
| 109 | [Local compactness reduced to control of the inner ends](src/EndEstimates/OneActualReferenceOnTheChangingSharp_RemainingInnerBoundaryAngles_58b2e527ba.lean#L25) | Theorem | Both |
| 110 | [A limiting section with its jets and all inner lapse traces](src/EndEstimates/OneActualVanishingParameterSequence_ChangingTheSubsequence_57c84013e6.lean#L36) | Theorem | Both |
| 111 | [Positive graph at parameter zero with the original traces](src/EndEstimates/EveryActuallyAdmittedShrinking_ItsOwnOriginalPhysicalRoster_53cd6dce8d.lean#L18) | Theorem | Both |
| 112 | [Height bounds on compact sets of the orbit space](src/EndEstimates/TheActualPositiveFillingStagesOfThe_UncutHorizontalMaximalLimit_d720092d7e.lean#L270) | Theorem | Both |
| 113 | [Recentering the sequence as the parameter tends to zero](src/EndEstimates/TheActualPositiveFillingStagesOfThe_UncutHorizontalMaximalLimit_d720092d7e.lean#L125) | Theorem | Both |
| 269 | [Relation between the rank-one graph equation and the rescaled metric](src/Horizontal/RankDivergence.lean#L27) | Theorem | Both |
| 270 | [Uniform comparison on spheres from convergence of the observed lapse](src/SectionEstimates/GRAPH_ACTUAL_UNIFORM_COMPARISON_SPHERES_FROM_ALL_REAL_RECEDING_SAMPLES.lean#L13) | Theorem | Separate |
| 271 | [Comparison at a finite rim from a uniform estimate on reflected limits](src/EndEstimates/AtOneTrueFixedPositiveRadiusEvery_PhysicalFirstJetExtraction_9646831f73.lean#L206) | Theorem | Separate |
| 272 | [Algebraic margin at the two comparison boundaries](verification/checks/Barriers.lean#L77) | Theorem | Supplement |
| 273 | [End estimates from the end condition on the original cut](src/Main/C30RPaperEndEstimates.lean#L21) | Theorem | End estimates root |
| 274 | [End estimates and rigidity data from a common choice of geometric witnesses](verification/checks/Joint.lean#L531) | Theorem | Supplement |
| 275 | [Separate application of the transition point lemma](verification/checks/Readback.lean#L236) | Theorem | Supplement |
| 305 | [Normal component bound at a finite comparison surface](src/EndEstimates/TheSameRegularMaximalGraphReadsThe_EveryFiniteComparisonRadius_73ea7d8fd2.lean#L58) | Theorem | Both |

## Section 14

[A scalar flux comparison](../exterior-classification.tex#L4552-L4816) · pp. 57–60

| ID | Mathematical content | Kind | Use |
| ---: | --- | --- | --- |
| 114 | [Local differential comparison of the signed fluxes](src/Flux/C30RSeatFluxOriginal.lean#L44) | Theorem | Separate |
| 115 | [Two-section pairing, compact bounds and oriented boundary terms](src/Flux/C30RSeatFluxGeometricMain.lean#L70) | Theorem | Separate |
| 116 | [Decay of the integrated outer flux error](src/Flux/C30RSeatFluxActualWholeSphereOutgoingLaw.lean#L19) | Theorem | Separate |
| 117 | [Uniform lower margin of 1/48 by an affine comparison](src/Integration/PairedFluxMargin.lean#L48) | Theorem | Classification |
| 118 | [The constants 75 and 195 by completing two squares](src/Integration/PairedFluxDoubleSquare.lean#L38) | Theorem | Classification |
| 119 | [Scalar estimate for the mixed vector terms](src/Integration/PairedFluxVScalar.lean#L65) | Theorem | Classification |
| 120 | [Vector and trace-free tensor bounds for the mixed remainder](src/Integration/PairedFluxActualMargin.lean#L30) | Theorem | Classification |
| 121 | [Control of the electric term and H(t) by 75 and 195 times the common source](src/Integration/PairedFluxGControl.lean#L22) | Theorem | Classification |
| 122 | [The factor 150 and coercivity on the two branches](src/Integration/PairedFluxResidual.lean#L27) | Theorem | Classification |
| 123 | [Nonnegativity and control of the gradient and defect](src/Integration/PairedFluxActualPhysicalBulkPrices.lean#L33) | Theorem | Classification |
| 124 | [Differential of the switching threshold](src/Integration/PairedFluxActualKillingLapseDerivative.lean#L118) | Theorem | Classification |
| 125 | [Identification of this differential using the Killing equations](src/Spinors/ActualTheSameOriginalHorizontalGauss_TheNativeThresholdFirstJet_77d1b0d41d.lean#L57) | Theorem | Classification |
| 126 | [Derivative of a differentiable maximum at a switch](src/Integration/PairedFluxWeakSwitch.lean#L41) | Theorem | Classification |
| 127 | [Zero normal curvature flux at a finite face](src/Flux/C30RSeatFluxCompatFaceShift.lean#L15) | Theorem | Classification |
| 128 | [Vanishing normal flux of the horizontal correction](src/Flux/C30RSeatFluxCompatFaceRaise.lean#L68) | Theorem | Classification |
| 129 | [Outer ADM flux in either frame orientation](src/Flux/C30RSeatFluxParityGraph.lean#L20) | Theorem | Both |
| 130 | [Extension of the weak identity across the seam](src/Spinors/ActualOneSidedPhysicalInteriorStokes_GlobalWeakSwitchedCurrentLaw_ce3b052d13.lean#L35) | Theorem | Classification |
| 131 | [Weak test identities for the two orders of the sheets](src/Spinors/ActualTheOneCanonicalMaxwellBookAnd_WeakLawsWithNoInputCurrents_5bc09a381e.lean#L21) | Theorem | Classification |
| 306 | [Positive weight controlling the defect for every admissible parameter](src/Integration/PairedFluxDefectCoercion.lean#L22) | Theorem | Classification |
| 307 | [A common weight on the parameter interval](src/Integration/PairedFluxDefectCoercion.lean#L93) | Theorem | Classification |

## Section 15

[Approximate Dirac solutions and rigidity](../exterior-classification.tex#L4817-L5090) · pp. 60–64

| ID | Mathematical content | Kind | Use |
| ---: | --- | --- | --- |
| 132 | [Weighted density of the Dirac range by the two weak Stokes identities](src/Spinors/ActualDoubleWeightedDiracDensityUses_RequiresMaxwellReflection_fddbb424ef.lean#L20) | Theorem | Classification |
| 133 | [Vanishing of the defect by strong convergence of the amplitude](src/Spinors/DefectVanish.lean#L17) | Theorem | Classification |
| 134 | [Consequences of equality for the second fundamental form and fields](src/Spinors/ActualGrowingCorePairedRigidity.lean#L16) | Theorem | Classification |
| 135 | [Equality and local parallel limits on the same double](src/SpinGeometry/OriginalPhysicalTheOneMeasuredGauss_TheOriginalDiracEqualityR4_2cbfb45be0.lean#L46) | Theorem | Classification |
| 136 | [Rigidity data used for recovery of the model](src/MaximalSections/S-Z/TheSameActualMeasuredDiracEqualityOn_BothExteriorModelsR3_c8ee44ab55.lean#L20) | Definition | Classification |
| 137 | [Dirac equality obtained from the original closed-tail input](src/SpinGeometry/OriginalPhysicalTheSameBareClosedEnd_InItsOriginalUnitClock_d8f35bc5ad.lean#L331) | Theorem | Classification |
| 138 | [Construction of the double including the case of disjoint copies](src/Spinors/ActualTheRealCompactFaceDoubleIsThe_BoundaryDefiningHeight_57b3ada76b.lean#L17) | Definition | Both |
| 139 | [Smooth spin transitions and the triple overlap law](src/Spinors/ActualMarkedPhysicalFibre.lean#L18) | Structure | Both |
| 140 | [Spin lift from relative homology and spherical frames](src/SpinGeometry/OriginalPhysicalCutAndItsSmoothLiftKeepTheEntireSameADMHarmonicFrame.lean#L98) | Theorem | Separate |
| 141 | [Metric, spin and measure on the physical section](src/SpinGeometry/OriginalPhysicalOneOriginalCutAndThe_DoubleWithoutACopiedField_426b8196a2.lean#L29) | Theorem | Separate |
| 142 | [Seed norm and Dirac residual at the distinguished end](src/SpinGeometry/ActualGrowingSpinor.lean#L53) | Theorem | Separate |
| 143 | [Weighted Hilbert representative and the unweighted pairing](src/Spinors/ActualWeightedDiracDuality.lean#L23) | Definition | Classification |
| 144 | [Smooth harmonic representative of the annihilator](src/Spinors/ActualMarkedGlobalSmoothNull.lean#L94) | Theorem | Classification |
| 145 | [Limit of the regularized integral with expanding cutoffs](src/Spinors/ActualMarkedVanishingCutoff.lean#L51) | Theorem | Classification |
| 146 | [First derivative identity for the squared norm](src/Spinors/ActualNativeSmoothAmplitudeObservation.lean#L49) | Theorem | Classification |
| 147 | [Vanishing along a ray by angular integration and growth](src/Spinors/ActualWeightedRayExcludesParallelAmplitude.lean#L79) | Theorem | Classification |
| 148 | [Propagation of zero along interior paths](src/Spinors/ActualOpenHalfAmplitudePropagation.lean#L14) | Theorem | Classification |
| 149 | [Vanishing of the global annihilator by the two half-space identities](src/Spinors/ActualDoubleSameAnnihilatorZero.lean#L22) | Theorem | Classification |
| 150 | [Growth coefficient on the reflected ray](src/Spinors/ActualTheReflectedDistinguishedRays_OnTheSamePhysicalDouble_9fcb6bca07.lean#L116) | Theorem | Classification |
| 151 | [Radial measure comparison for density and normalization](src/Spinors/ActualTheOneOriginalADMTailProduces_AnyCopiedElectricField_f3103d44f5.lean#L22) | Theorem | Classification |
| 152 | [Approximate Dirac solutions with the two scalar error bounds](src/Spinors/ActualTheSamePhysicalDoubleAndItsOne_PrescribingWeightedDensity_4f75ab5527.lean#L21) | Theorem | Classification |
| 153 | [Agreement of the sequence with the seed near infinity](src/Spinors/ActualGrowingSameSequenceTrace.lean#L62) | Theorem | Classification |
| 154 | [Control of the geometric defect and the modified connection along the sequence](src/Spinors/ActualTheOneOriginalADMAnchorAndIts_TheSamePhysicalGaussDefect_ccf5784de7.lean#L25) | Theorem | Classification |
| 155 | [Local parallel spinor nonzero at the center](src/Recovery/ActualSameManifoldDevelopsFromLocalImprovedSpin.lean#L19) | Structure | Classification |
| 156 | [Field vanishing followed by the local modified parallel limit](src/Spinors/ActualASingleSequenceOfGenuineDirac_RigidityOutputsOnAllCores_1734438a49.lean#L67) | Theorem | Classification |
| 157 | [Electric field as the gradient of the logarithm of the potential plus lapse](src/Models/C30_R_ACTUAL_THE_SAME_MEASURED_DIRAC_PHYSICAL_SPINORS_M426_R2_6fd9b443db.lean#L100) | Theorem | Classification |
| 158 | [Recovery of the gradient and the zero second fundamental form](src/Models/C30_R_ACTUAL_THE_SAME_MEASURED_DIRAC_PHYSICAL_SPINORS_M426_R2_6fd9b443db.lean#L26) | Theorem | Classification |
| 159 | [Smooth spin lift of the frame atlas from a singular cochain](src/SpinGeometry/OriginalPhysicalSingularPrimitive_LiftOfTheEntireOriginalAtlas_6a38c38f7b.lean#L135) | Theorem | Both |
| 160 | [Compatibility of this lift with the ADM frame](src/SpinGeometry/OriginalPhysicalCutAndItsSmoothLiftKeepTheEntireSameADMHarmonicFrame.lean#L37) | Theorem | Both |
| 161 | [Growing seed with prescribed support and asymptotic germ](src/Spinors/ActualMarkedGrowingSeedConstruction.lean#L113) | Theorem | Classification |
| 162 | [Seed amplitude and Dirac residual in the same conformal frame](src/Spinors/ActualMarkedGrowingNativeDiracReceipt.lean#L52) | Theorem | Classification |
| 163 | [Compactly supported tests for the annihilator](src/Spinors/ActualTheNativeWeakLawsAndTheSame_CompactDoubleDiracProbeBook_8d91976748.lean#L32) | Theorem | Classification |
| 276 | [Lichnerowicz identity in the normal frame](src/Spinors/LichnerowiczJet.lean#L35) | Theorem | Separate |
| 308 | [Regularized energy identity from the Dirac current](src/Spinors/ActualRealPairCurvatureEnergy.lean#L44) | Theorem | Classification |
| 309 | [Curvature contraction in the spin representation](src/Spinors/ActualRealPairCurvatureEnergy.lean#L14) | Theorem | Classification |
| 310 | [Intrinsic unweighted spin energy identity](src/Spinors/ActualNativeArbitraryNormCurrent.lean#L93) | Theorem | Classification |
| 311 | [The global primitive in a stationary chart when the horizontal curvature vanishes](src/Integration/ActualPeriodElimination.lean#L51) | Theorem | Separate |

## Section 16

[Recovery of the exterior and the Maxwell field](../exterior-classification.tex#L5091-L5434) · pp. 64–68

| ID | Mathematical content | Kind | Use |
| ---: | --- | --- | --- |
| 164 | [Developing map onto a punctured space with distinct centers](src/Recovery/ActualFinitePhysicalEndsConstructAllPuncturesForTheSameAtlas.lean#L58) | Theorem | Separate |
| 165 | [Finite pole expansion after passage to the Green limits](src/Recovery/ActualGreenPoleLimit.lean#L62) | Theorem | Separate |
| 166 | [One-pole Majumdar–Papapetrou matching implies extremal Reissner–Nordström matching](src/Forward/RN_ACTUAL_NORMALIZED_SINGLE_POLE_ANGLE_EXTREME_KN_MATCH_M25_36a079bc86.lean#L43) | Theorem | Classification |
| 167 | [Recovery of the two families on the same geometry](src/MaximalSections/S-Z/TheSameActualMeasuredDiracEqualityOn_BothExteriorModelsR3_c8ee44ab55.lean#L34) | Theorem | Classification |
| 168 | [Transport of the mass, charges and end count to the original exterior](src/MaximalSections/S-Z/TheSameCompleteOriginalExterior_ItsPositiveADMClockRescaling_33810a2bc7.lean#L78) | Theorem | Classification |
| 169 | [End count and individual charges in the global multicenter chart](src/Forward/MP_ACTUAL_ALL_TRUE_ORBIT_ENDS_AND_CENTER_CHARGES_FROM_ANY_MATCHED_H_M16.lean#L23) | Theorem | Classification |
| 170 | [One duality angle for the flux at infinity and the center fluxes](src/Forward/MP_ACTUAL_SAME_DUAL_GIVES_LITERAL_ORIGINAL_AND_ALL_LABEL_CHARGES_M15.lean#L20) | Theorem | Classification |
| 171 | [Uniqueness of the positive time normalization at the chosen end](src/Recovery/ActualOriginalADMChartProducesPublishedStationaryNormalization.lean#L61) | Theorem | Separate |
| 172 | [Comparison of orientations on a connected open set](src/Recovery/ActualTwoRealHodgeChoicesDifferByOneGlobalSignEvenAtZeros.lean#L20) | Theorem | Classification |
| 173 | [Constant sign relating the two physical Hodge duals](src/Recovery/ActualTwoRealHodgeChoicesDifferByOneGlobalSignEvenAtZeros.lean#L58) | Theorem | Classification |
| 174 | [Flat development from the local parallel spinors](src/Recovery/ActualSameManifoldDevelopsFromLocalImprovedSpin.lean#L74) | Theorem | Classification |
| 175 | [Surjectivity and injectivity of the developing map](src/Recovery/ProperDeveloping.lean#L63) | Theorem | Classification |
| 176 | [Homeomorphism on the punctured target](src/Recovery/ActualPuncturedHomeomorphism.lean#L56) | Theorem | Classification |
| 177 | [Separation of the punctures and exclusion of interior preimages](src/Recovery/ActualCylindersAllPunctures.lean#L18) | Theorem | Classification |
| 178 | [Smooth inverse of the punctured developing map](src/Recovery/ActualPuncturedDevelopmentGetsNativeSmoothMarking.lean#L39) | Theorem | Classification |
| 179 | [Unit stationary normalization on the original far spheres](src/Recovery/ActualOriginalADMChartProducesPublishedStationaryNormalization.lean#L18) | Theorem | Both |
| 180 | [Positivity of the pole residues from the inner flux and mean value](src/Recovery/ActualMPInnerGradient.lean#L12) | Theorem | Classification |
| 181 | [Green representation as a sum of positive poles](src/Recovery/ActualMPGreenRepresentation.lean#L17) | Theorem | Classification |
| 182 | [Centers, coefficients and fluxes determined by the physical lapse](src/Recovery/ActualTrueFlatPuncturesGiveThePublishedMPCentersAndScalar.lean#L54) | Theorem | Classification |
| 183 | [Asymptotic affine control and positive Jacobian of the development](src/Recovery/ActualSamePremodelADMSeedForUnivalentCovering.lean#L19) | Theorem | Classification |
| 277 | [Metric on the Kerr–Newman model](src/Main/MODEL_FOUNDATION_R3.lean#L44) | Definition | Classification |
| 278 | [Electric two-form of unit charge in the model frame](src/Main/MODEL_FOUNDATION_R3.lean#L76) | Definition | Classification |
| 279 | [Potential of the Majumdar–Papapetrou metric](src/Main/MODEL_FOUNDATION_R3.lean#L104) | Definition | Classification |
| 280 | [Metric of the Majumdar–Papapetrou model](src/Main/MODEL_FOUNDATION_R3.lean#L107) | Definition | Classification |
| 281 | [Maxwell field of the Majumdar–Papapetrou model](src/Main/MODEL_FOUNDATION_R3.lean#L115) | Definition | Classification |
| 312 | [Spatial derivatives of the static lapse](src/Recovery/ActualTheTrueForwardSliceTensorSlots_HarmonicEquationOnEachChart_fe89f2c038.lean#L41) | Theorem | Separate |
| 313 | [Harmonic equation in the positive static chart](src/Recovery/ActualTheOriginalPositiveStatic_FromThePhysicalSpinCost_a2eb4364c8.lean#L11) | Theorem | Separate |
| 314 | [Time and orbit point in the product chart](src/Recovery/ActualTheSameOriginalPhysicalWindows_AndTheirHarmonicLogLapse_302326b287.lean#L46) | Theorem | Separate |
| 315 | [Vanishing Hessian implies a parallel electric gradient](src/Forward/KN_ACTUAL_VANISHING_ORIGINAL_TRUE_COORDINATE_SLOTS_M30_d5b3422bea.lean#L53) | Theorem | Classification |
| 316 | [Development and parallel electric field in the non-Majumdar–Papapetrou branch](src/Models/C30_R_ACTUAL_NON_MP_RAW_SECTIONS_IN_EVERY_ORIGINAL_CHART_M265_84bc1d5dcf.lean#L106) | Theorem | Classification |
| 317 | [From the round cylinder data to the Kerr–Newman family](src/Forward/KN_ACTUAL_ORIGINAL_ROUND_TRANSFORMED_CLASSIFICATION_M33_91772e3bd8.lean#L36) | Theorem | Separate |
| 318 | [Kerr–Newman metric in the nonpolar cylinder chart](src/Models/C30_R_ACTUAL_THE_RAW_FOUR_KILLING_ACTION_M368_R5_4d05d26226.lean#L18) | Theorem | Classification |
| 319 | [Self-dual electromagnetic field in the cylinder chart](src/Models/C30_R_ACTUAL_THE_SAME_PHYSICAL_TRUE_SPACETIME_HODGE_M375_R3_742d3af74a.lean#L16) | Theorem | Classification |

## Section 17

[Realization of the classified exteriors](../exterior-classification.tex#L5435-L5644) · pp. 68–70

| ID | Mathematical content | Kind | Use |
| ---: | --- | --- | --- |
| 184 | [Realization of all admissible dyonic Kerr–Newman parameters](src/SpinGeometry/OriginalPhysicalTheSameNativeKerr_RetainsItsLiteralCofinalCut_c6b7eca0ae.lean#L216) | Theorem | Classification |
| 185 | [Realization of any positive configuration of at least two distinct centers](src/SpinGeometry/OriginalPhysicalTheSameNative_RetainsItsLiteralCofinalCut_f432c24d44.lean#L224) | Theorem | Classification |
| 186 | [Both realizations with compact remainders on the original cuts](src/SpinGeometry/OriginalPhysicalThePublishedC30RRoot_BothNativeModelRealizations_a4ff406103.lean#L34) | Theorem | Classification |
| 187 | [Positive orientation of the Cartesian frame](src/Realization/KN_ACTUAL_PUBLIC_FULL_CARTESIAN_POSITIVE_FRAME_R3.lean#L19) | Theorem | Classification |
| 188 | [Frame independence of the Hodge star](src/Realization/KN_ACTUAL_PUBLIC_STAR_IN_ANY_POSITIVE_FRAME_R6.lean#L60) | Theorem | Classification |
| 189 | [Kerr–Newman metric and electromagnetic components in one frame](src/Realization/KN_ACTUAL_PUBLIC_STAR_EQUALS_NATIVE_MAGNETIC_PENCIL_R3_M5.lean#L19) | Theorem | Classification |
| 190 | [The signed axial integral gives angular momentum Ma](src/Models/KN_MODEL_CALIBRATION_PUBLISHED_MOMENT_M6.lean#L49) | Theorem | Classification |
| 191 | [One duality convention for the distant and small spheres](src/Realization/MP_ACTUAL_FAR_AND_INNER_PUBLISHED_CHARGES_SAME_FIELD_R15.lean#L17) | Theorem | Classification |
| 192 | [Normalization of the angular directions on the coordinate sphere](src/Realization/ACTUAL_COORDINATE_SPHERE_TRUE_ANGULAR_COLUMNS_R3.lean#L45) | Theorem | Classification |
| 282 | [Matching data returned by a multicenter realization](src/Main/CLASSIFICATION_TARGET_G_R2.lean#L285) | Definition | Classification |
| 283 | [Matching data returned by a dyonic realization](src/Main/CLASSIFICATION_TARGET_G_R2.lean#L299) | Definition | Classification |
| 284 | [Realization in terms of mass, spin and the pair of charges](verification/checks/Readback.lean#L136) | Theorem | Supplement |
| 285 | [Realization in terms of the individual center data](verification/checks/Readback.lean#L157) | Theorem | Supplement |

## Section 18

[Inner ends and components of the future horizon](../exterior-classification.tex#L5645-L5778) · pp. 70–71

| ID | Mathematical content | Kind | Use |
| ---: | --- | --- | --- |
| 286 | [Persistence of a positive gap](verification/checks/Coverage.lean#L22) | Theorem | Supplement |
| 287 | [Continuation on a transverse disk](verification/checks/Coverage.lean#L63) | Theorem | Supplement |
| 288 | [First exit for a continuous signed gap](verification/checks/Coverage.lean#L87) | Theorem | Supplement |
| 289 | [Component count for a disjoint covering by connected open sets](verification/checks/Coverage.lean#L111) | Theorem | Supplement |

## Section 19

[Extending the coordinate representative inward](../exterior-classification.tex#L5779-L5881) · pp. 72–73

| ID | Mathematical content | Kind | Use |
| ---: | --- | --- | --- |
| 290 | [Domain associated with the full coordinate representative](verification/checks/Representative.lean#L22) | Definition | Supplement |
| 291 | [Inclusion of the distant-tail domain](verification/checks/Representative.lean#L25) | Theorem | Supplement |
| 292 | [Equality under pairwise communication up to stationary translation](verification/checks/Representative.lean#L31) | Theorem | Supplement |
| 293 | [Radial bounds from the model cone](verification/checks/Representative.lean#L57) | Theorem | Supplement |
| 294 | [Scalar obstruction to crossing a root outwards](verification/checks/Representative.lean#L94) | Theorem | Supplement |
| 295 | [Rate estimate for the proposed Cauchy time](verification/checks/Representative.lean#L135) | Theorem | Supplement |
| 296 | [Algebraic witness at radius three halves](verification/checks/Representative.lean#L147) | Theorem | Supplement |

## Section A

[Interior estimates for scalar equations](../exterior-classification.tex#L5882-L6096) · pp. 73–75

| ID | Mathematical content | Kind | Use |
| ---: | --- | --- | --- |
| 193 | [Lower bound for a weak supersolution on a smaller ball](src/Graphs/APPENDIX_QUANTITATIVE_WEAK_PHASE_R4.lean#L11) | Theorem | Both |
| 194 | [Uniform interior Hölder estimate for a linear equation](src/Graphs/APPENDIX_ACTUAL_LOCAL_LINEAR_DATA.lean#L28) | Theorem | Both |
| 195 | [Interior second derivatives and Hölder bounds for the quasilinear solution](src/Graphs/APPENDIX_ACTUAL_QUASILINEAR_SAME_HOLDER_HESSIAN.lean#L15) | Theorem | Both |
| 320 | [Classical differentiability from the local Hölder bounds](src/Schauder/ACTUAL_HOLDER_AFFINE_RETURN_R4.lean#L22) | Theorem | Both |
| 321 | [Absorption of the Hessian term in the normalized Schauder estimate](src/Schauder/ACTUAL_NORMALIZED_SMOOTH_ABSORBED_R2.lean#L15) | Theorem | Both |
