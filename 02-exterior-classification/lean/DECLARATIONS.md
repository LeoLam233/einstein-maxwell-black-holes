# Lean declarations by section

[Proof guide](PAPER.md) · [Equations](EQUATIONS.md) · [Source and verification](README.md)

Select a mathematical description to open the declaration at its source line. The numbers identify rows of `verification/paper-index.tsv` in the [source archive](exterior-classification-lean.tar.gz). The table there also gives the fully qualified name, original file, line, file digest and transitive axiom set.

The last column records paths in the kernel dependency graph. Each step follows a reference in a proof or definition body. The two starting points are the [classification](preview/proof/C30RPaperClassification.lean#L34) and the [end estimates](preview/proof/C30RPaperEndEstimates.lean#L21). An entry marked **Both** can be reached from either starting point. **Separate** means a project result outside these two dependency closures. **Supplement** denotes a declaration in the 15 additional modules. Separate results are checked in the project replay. Supplementary results are also checked in the extended replay.

The 321 entries comprise 267 theorems, 40 definitions and 14 structures. They provide selected points of entry to the proof. The full inventory is produced by the [verification commands](README.md#local-verification).

[1](#section-1) · [2](#section-2) · [3](#section-3) · [4](#section-4) · [5](#section-5) · [6](#section-6) · [7](#section-7) · [8](#section-8) · [9](#section-9) · [10](#section-10) · [11](#section-11) · [12](#section-12) · [13](#section-13) · [14](#section-14) · [15](#section-15) · [16](#section-16) · [17](#section-17) · [18](#section-18) · [19](#section-19) · [A](#section-a)

## Section 1

[The exterior classification problem](../exterior-classification.tex#L1-L328) · pp. 1–4

| ID | Mathematical content | Kind | Use |
| ---: | --- | --- | --- |
| 001 | [Stationary electrovacuum, cut, global hyperbolicity and nonempty horizon](preview/proof/INPUT_FOUNDATION.lean#L233) | Structure | Both |
| 002 | [Classification and both realizations with closed tails](preview/sections/1/002.lean#L31) | Definition | Classification |
| 003 | [Orbit ends, mass, charges and the two families of exteriors](preview/proof/CLASSIFICATION_TARGET_G_R2.lean#L216) | Definition | Classification |
| 004 | [Equivalence of the closed-tail decomposition and the compact remainder](preview/proof/C30RSeatSpin/OriginalClosedPhysicalAFDecompositionExactlyPaysItsCofinalCore.lean#L105) | Theorem | Both |
| 005 | [Classification in the closed-tail formulation](preview/proof/C30RPublishedEinsteinMaxwellClassificationOnItsLiteralOriginalClosedAFCuts.lean#L16) | Theorem | Classification |
| 196 | [Source-free field equations](preview/proof/INPUT_FOUNDATION.lean#L21) | Definition | Both |
| 197 | [Geometric falloff on a spatial end](preview/proof/INPUT_FOUNDATION.lean#L34) | Definition | Both |
| 198 | [End chart on the original cut](preview/proof/INPUT_FOUNDATION.lean#L190) | Structure | Both |
| 199 | [Exterior defined by two-way chronological communication](preview/proof/CAUSAL.lean#L70) | Definition | Both |
| 200 | [Global hyperbolicity on the exterior](preview/proof/INPUT_FOUNDATION.lean#L72) | Definition | Both |
| 201 | [Embedded acausal spacelike cut](preview/proof/PHYSICAL_GEOMETRY.lean#L55) | Structure | Both |
| 202 | [Topological ends by components outside compact sets](preview/proof/INPUT_FOUNDATION.lean#L116) | Structure | Both |
| 203 | [Inner ends of the stationary orbit space](preview/proof/INPUT_FOUNDATION.lean#L128) | Definition | Classification |
| 204 | [Literal geometric input including the open tails](preview/verification/checks/RawCut.lean#L98) | Structure | Supplement |
| 205 | [Data preserved under reduction of the end list](preview/verification/checks/Reduction.lean#L202) | Definition | Supplement |
| 206 | [Reduction of a possibly redundant family of end charts](preview/verification/checks/Reduction.lean#L210) | Theorem | Supplement |
| 207 | [Open tails and compact remainder in the ambient closure](preview/verification/checks/Readback.lean#L22) | Definition | Supplement |
| 208 | [Literal form of the compact remainder](preview/verification/checks/Readback.lean#L27) | Theorem | Supplement |
| 209 | [Compactness for every later choice of radii](preview/verification/checks/Readback.lean#L40) | Theorem | Supplement |
| 210 | [Representation of every end of the original cut](preview/proof/C30REndDirections.lean#L133) | Definition | Both |
| 211 | [Equivalence of end representation and the compact remainder](preview/proof/C30REndDirections.lean#L480) | Theorem | Both |
| 212 | [Four equivalent versions of the end condition](preview/verification/checks/Readback.lean#L30) | Theorem | Supplement |
| 213 | [Invariance of the exterior under a later radial cutoff](preview/proof/DOC_ORIGINAL_ACTUAL_TAIL_R2.lean#L223) | Theorem | Separate |
| 214 | [Past and future of the tail from one stationary line](preview/proof/DOC_ORIGINAL_ACTUAL_TAIL_R2.lean#L74) | Theorem | Both |
| 215 | [Causal convexity by push-up](preview/proof/DOC_SET_GEOMETRY_R2.lean#L252) | Theorem | Separate |
| 216 | [Exterior classification and both families of realizations](preview/proof/C30RPaperClassification.lean#L34) | Theorem | Classification root |
| 217 | [Forward statement with the end count and physical fields displayed](preview/verification/checks/Readback.lean#L50) | Theorem | Supplement |
| 218 | [Realizations followed by recovery of the end count](preview/verification/checks/Readback.lean#L89) | Theorem | Supplement |
| 219 | [Classification and estimates from the literal geometric data](preview/verification/checks/Readback.lean#L203) | Theorem | Supplement |
| 220 | [Classification, discriminant, unique count and end estimates](preview/verification/checks/Readback.lean#L65) | Theorem | Supplement |
| 221 | [Electric and magnetic fluxes on the original spheres](preview/proof/CLASSIFICATION_TARGET_G_R2.lean#L178) | Definition | Classification |
| 222 | [Mass and time scale from the rest-frame expansion](preview/proof/CLASSIFICATION_TARGET_G_R2.lean#L198) | Definition | Classification |
| 223 | [Admissible Kerr–Newman parameters](preview/proof/MODEL_FOUNDATION_R3.lean#L17) | Structure | Classification |
| 224 | [Matching of the stationary field, metric and Maxwell field in the Kerr–Newman family](preview/proof/MODEL_FOUNDATION_R3.lean#L320) | Definition | Classification |
| 225 | [Degeneracy at the Kerr–Newman horizon](preview/proof/CLASSIFICATION_TARGET_G_R2.lean#L99) | Definition | Classification |
| 226 | [Angular momentum from the stationary model slices](preview/proof/CLASSIFICATION_TARGET_G_R2.lean#L64) | Definition | Classification |
| 227 | [Positive masses and distinct centers](preview/proof/MODEL_FOUNDATION_R3.lean#L93) | Structure | Classification |
| 228 | [Metric and field with one common angle in the multicenter family](preview/proof/MODEL_FOUNDATION_R3.lean#L237) | Definition | Classification |
| 229 | [Charges on the physical small spheres](preview/proof/CLASSIFICATION_TARGET_G_R2.lean#L168) | Definition | Classification |
| 230 | [Degeneracy of every multicenter horizon](preview/proof/CLASSIFICATION_TARGET_G_R2.lean#L131) | Definition | Classification |
| 231 | [Discriminant, charges and case split](preview/verification/checks/Consequences.lean#L19) | Definition | Supplement |
| 232 | [Derivation of the case split from the classification](preview/verification/checks/Consequences.lean#L38) | Theorem | Supplement |
| 233 | [Distinct centers with prescribed total mass](preview/verification/checks/Consequences.lean#L80) | Theorem | Supplement |
| 234 | [Realizations at fixed mass for every count of at least two](preview/verification/checks/Endpoint.lean#L21) | Theorem | Supplement |
| 235 | [Realizations with two and three centers at the same mass](preview/verification/checks/Endpoint.lean#L31) | Theorem | Supplement |
| 236 | [Uniqueness of the count for one exterior](preview/verification/checks/Unique.lean#L24) | Theorem | Supplement |
| 237 | [Invariance of the squared charge under orientation change](preview/verification/checks/Unique.lean#L89) | Theorem | Supplement |
| 238 | [Uniqueness of time normalization](preview/verification/checks/Unique.lean#L32) | Theorem | Supplement |
| 239 | [Uniqueness of the spin given matching, mass and squared charge](preview/verification/checks/Spin.lean#L110) | Theorem | Supplement |
| 297 | [Closed-tail decomposition and compactness at the inner coordinate boundary](preview/verification/checks/ClosedEnds.lean#L20) | Theorem | Supplement |
| 298 | [Independent verification of the topological end criterion](preview/verification/checks/EndDirections.lean#L404) | Theorem | Supplement |
| 299 | [A path with bounded speed starting sufficiently far out stays in the tail](preview/verification/checks/Intrinsic.lean#L524) | Theorem | Supplement |
| 300 | [Recovery of classification and end estimates from representation of the cut ends](preview/verification/checks/EndApplication.lean#L41) | Theorem | Supplement |

## Section 2

[Normalization at an asymptotically flat end](../exterior-classification.tex#L329-L600) · pp. 4–8

| ID | Mathematical content | Kind | Use |
| ---: | --- | --- | --- |
| 006 | [Killing field limit with second derivative bounds](preview/proof/TOD2_NORM_ORIGINAL_KILLING_FULL_O2_R2.lean#L19) | Theorem | Both |
| 007 | [Dichotomy between a uniform timelike margin and a null limit](preview/proof/TOD2_NORM_ACTUAL_NULL_OR_TIMELIKE_ORIGINAL_R3.lean#L54) | Theorem | Both |
| 008 | [Exclusion of the null limit by circulation on a common plane](preview/proof/TOD2_NORM_ACTUAL_EVENTUAL_STRICT_TIMELIKE_FROM_STOKES_R7.lean#L25) | Theorem | Both |
| 009 | [Uniform timelike margin at the chosen end](preview/proof/TOD2_NORM_ACTUAL_EVENTUAL_STRICT_TIMELIKE_FROM_STOKES_R7.lean#L106) | Theorem | Both |
| 240 | [Pointwise Killing transport estimates](preview/proof/TOD2_NORM_GLOBAL_KID_ACTUAL_POINT_TRANSPORT_R15.lean#L23) | Theorem | Both |
| 301 | [One-dimensional square-root gradient estimate from a second derivative bound](preview/proof/TOD2_NORM_POSITIVE_LAPSE_TAYLOR_R5.lean#L47) | Theorem | Both |
| 302 | [Exact transverse derivative of the planar twist component](preview/proof/TOD2_NORM_ACTUAL_TRANSVERSE_VERTICAL_PRICE_IDENTITY_R3.lean#L42) | Theorem | Both |
| 303 | [Square-integral estimates for the Maxwell pair on the same plane](preview/proof/TOD2_NORM_SAME_PLANE_POSITIVE_LAPSE_L2_ROWS.lean#L32) | Theorem | Both |

## Section 3

[Finite area flux and regularity of the horizon sheets](../exterior-classification.tex#L601-L979) · pp. 8–13

| ID | Mathematical content | Kind | Use |
| ---: | --- | --- | --- |
| 010 | [Simple connectivity of the exterior](preview/proof/DOC_ACTUAL_SIMPLY_CONNECTED_R2.lean#L91) | Theorem | Both |
| 011 | [Test flux between zero and the area of the translated sphere](preview/proof/TOD6_ACTUAL_FINITE_DISTRIBUTION_CAP.lean#L26) | Theorem | Both |
| 012 | [Area bound in the limit of the translated spheres](preview/proof/TOD6_ACTUAL_LIMIT_DISTRIBUTION_CAP.lean#L20) | Theorem | Both |
| 013 | [Stationarity of the limiting distribution](preview/proof/NULL_AREA_ACTUAL_DISTRIBUTION_STATIONARY.lean#L25) | Theorem | Both |
| 014 | [Recurrence on its support](preview/proof/TOD6_ACTUAL_RECURRENT_HORIZON_R2.lean#L21) | Theorem | Both |
| 015 | [Growth of the differential along a returning sequence](preview/proof/TOD6_ACTUAL_NULL_AREA_ESCAPING_RETURN_R8.lean#L20) | Theorem | Both |
| 016 | [Vanishing of the limiting test distribution](preview/proof/TOD6_ACTUAL_NULL_AREA_DISTRIBUTION_ZERO.lean#L20) | Theorem | Both |
| 017 | [Future horizon chart with vanishing distribution](preview/proof/TOD6_ACTUAL_HORIZON_BOTH_ZERO_BOXES_FROM_ORIGINAL_INPUT_R3.lean#L22) | Theorem | Both |
| 018 | [Nullity, total geodesy and both electromagnetic traces](preview/proof/TOD6_ACTUAL_HORIZON_BOTH_SMOOTH_PHYSICAL_RIGIDITY_FROM_ORIGINAL_INPUT.lean#L23) | Definition | Both |
| 019 | [Smoothness and rigidity on the visible future sheet](preview/proof/TOD6_ACTUAL_HORIZON_BOTH_SMOOTH_PHYSICAL_RIGIDITY_FROM_ORIGINAL_INPUT.lean#L55) | Theorem | Both |
| 020 | [The corresponding past sheet by time reversal](preview/proof/TOD6_ACTUAL_HORIZON_BOTH_SMOOTH_PHYSICAL_RIGIDITY_FROM_ORIGINAL_INPUT.lean#L63) | Theorem | Both |
| 021 | [Uniqueness of the distinguished orbit end](preview/proof/DOC_ACTUAL_DISTINGUISHED_ORBIT_END_UNIQUE.lean#L36) | Theorem | Separate |
| 022 | [Path connectedness of the domain of outer communications](preview/proof/DOC_ORIGINAL_ACTUAL_TAIL_R2.lean#L239) | Theorem | Both |
| 023 | [Openness of that domain](preview/proof/DOC_ACTUAL_PROPER_FREE_ACTION_R2.lean#L59) | Theorem | Both |
| 241 | [Properness of the orbit action](preview/proof/DOC_ACTUAL_PROPER_FREE_ACTION_R2.lean#L112) | Theorem | Both |
| 242 | [Freeness of the stationary action](preview/proof/DOC_ACTUAL_PROPER_FREE_ACTION_R2.lean#L157) | Theorem | Both |

## Section 4

[Exterior wedges at the intersection of the horizons](../exterior-classification.tex#L980-L1099) · pp. 13–14

| ID | Mathematical content | Kind | Use |
| ---: | --- | --- | --- |
| 024 | [Opposite exterior quadrants at a corner](preview/proof/TOD6_HORIZON_ACTUAL_CORNER_ORIGINAL_TWO_QUADRANTS_EXACT_BRANCH_GERMS_R2.lean#L17) | Theorem | Both |
| 025 | [At most two exterior side labels over a point](preview/proof/TOD6_HORIZON_ACTUAL_SEPARATED_ACTUAL_PROJECTION_SURJECTIVE_TWO_FIBER.lean#L40) | Theorem | Both |
| 026 | [Local compact bounds for the inverse images of the side projection](preview/proof/TOD6_HORIZON_ACTUAL_SEPARATED_ACTUAL_ALL_CLOSURE_PHYSICAL_BUFFER_R4.lean#L13) | Theorem | Both |
| 027 | [Properness of the separated projection](preview/proof/TOD6_HORIZON_ACTUAL_SEPARATED_ACTUAL_PROJECTION_COMPACT_PREIMAGE_R5.lean#L12) | Theorem | Both |
| 243 | [Smooth dependence of the graph Hessian on its first jet](preview/proof/TOD6_HORIZON_ACTUAL_CORNER_PHYSICAL_HESSIAN_SMOOTH_JET_RHS_R4.lean#L18) | Theorem | Both |
| 244 | [Hessian estimate for the difference of two sheets](preview/proof/TOD2_WEDGE_TRUE_GAP_PRICE_R3.lean#L79) | Theorem | Both |
| 245 | [Taylor remainder for a positive gap on a segment](preview/proof/TOD6_HORIZON_ACTUAL_CORNER_GAP_TAYLOR_FROM_HESSIAN_R3.lean#L13) | Theorem | Separate |

## Section 5

[Excluding additional initial ends from the exterior](../exterior-classification.tex#L1100-L1390) · pp. 14–18

| ID | Mathematical content | Kind | Use |
| ---: | --- | --- | --- |
| 028 | [Finite projected area on other ends for a chosen label](preview/proof/TOD6_OTHER_END_ACTUAL_ORIGINAL_FINITE_SITES_SAME_PROJ_AREA.lean#L21) | Theorem | Separate |
| 029 | [Eventual containment of the selected tail in one marked end](preview/proof/TOD6_OTHER_END_ACTUAL_SELECTED_FITS_ORIGINAL_FINITE_SITE_R4.lean#L17) | Theorem | Both |
| 030 | [Compactness after truncation given exclusion of the other ends](preview/proof/TOD6_OTHER_END_ACTUAL_TRUNCATED_SEPARATED_CUT_COMPACT_FROM_FINITE_CORE.lean#L16) | Theorem | Both |
| 031 | [Disjoint decomposition into the compact remainder and open tails](preview/proof/TOD6_OTHER_END_ACTUAL_ORIGINAL_CO_FINAL_CORE_EQUIV_EXACT_COVER.lean#L15) | Theorem | Both |
| 032 | [Projected area bound for a fixed component and sphere](preview/proof/TOD6_OTHER_END_ACTUAL_ORIGINAL_COMPONENT_FINITE_PROJECTED_AREA_COFINAL_R4.lean#L23) | Theorem | Both |
| 033 | [Radius bound on every other end by exclusion of merging directions](preview/sections/5/033.lean#L14) | Theorem | Both |
| 034 | [Combination of the radius bounds with the original compact remainder](preview/sections/5/034.lean#L21) | Theorem | Both |
| 035 | [Compact truncations retaining the separated edge](preview/sections/5/035.lean#L17) | Theorem | Both |
| 036 | [Ambient closedness of sufficiently late closed tails](preview/proof/TOD6_OTHER_END_ACTUAL_SELECTED_CLOSED_TAIL_AMBIENT_R3.lean#L20) | Theorem | Both |
| 037 | [Escape of the selected coordinates from ambient compact sets](preview/proof/TOD6_OTHER_END_ACTUAL_SELECTED_ESCAPES_AMBIENT_COMPACT_R3.lean#L15) | Theorem | Both |
| 038 | [Cofinality of the selected and marked tails](preview/proof/TOD6_OTHER_END_ACTUAL_SELECTED_MATCHES_FINITE_SITE_COFINALLY_R4.lean#L20) | Theorem | Both |
| 246 | [Normal derivative bound given the Weingarten identity](preview/proof/TOD6_OTHER_END_ACTUAL_CARTESIAN_NORMAL_DERIVATIVE_PRICE_R2.lean#L14) | Theorem | Separate |

## Section 6

[Compact invariant sets of null generators](../exterior-classification.tex#L1391-L1567) · pp. 18–20

| ID | Mathematical content | Kind | Use |
| ---: | --- | --- | --- |
| 039 | [Exclusion of a compact invariant family of normalized null directions](preview/sections/6/039.lean#L16) | Theorem | Both |
| 040 | [A complete trapped orbit would give a compact invariant set](preview/sections/6/040.lean#L17) | Theorem | Both |
| 041 | [Exclusion of trapping on the two ordinary sheets](preview/sections/6/041.lean#L17) | Theorem | Both |

## Section 7

[A smooth spacelike cut from the closure hypothesis](../exterior-classification.tex#L1568-L1876) · pp. 20–24

| ID | Mathematical content | Kind | Use |
| ---: | --- | --- | --- |
| 042 | [First time coordinate and vertical lines from the marked cut](preview/sections/7/042.lean#L23) | Theorem | Both |
| 043 | [Conditions on the smooth acausal section and its finite edge](preview/sections/7/043.lean#L29) | Definition | Both |
| 044 | [Construction of the section from the original cut](preview/sections/7/043.lean#L57) | Theorem | Both |
| 247 | [Smooth temporal function on the thickening with both prescribed signs](preview/sections/7/247.lean#L19) | Theorem | Separate |
| 248 | [Two signs for the temporal function used in the weak graph](preview/sections/7/248.lean#L21) | Theorem | Separate |

## Section 8

[The stationary quotient and all its inner ends](../exterior-classification.tex#L1877-L2488) · pp. 24–32

| ID | Mathematical content | Kind | Use |
| ---: | --- | --- | --- |
| 045 | [Proper projection, mixed edge and coorientation of the degree section](preview/sections/8/045.lean#L20) | Structure | Both |
| 046 | [First covering of the stationary quotient](preview/sections/8/046.lean#L88) | Theorem | Both |
| 047 | [Surjection from edge components onto inner ends](preview/proof/C30RSeatEndsAngularPhysicalRoot.lean#L17) | Theorem | Separate |
| 048 | [A common injective parametrization and unique preimages off the core](preview/sections/8/048.lean#L18) | Theorem | Separate |
| 049 | [Radial jets of the periodic Gaussian null equations at all orders](preview/proof/TOD2_CORNER_GNC_ACTUAL_ORIGINAL_PERIODIC_ALL_RADIAL_JETS_R2.lean#L13) | Theorem | Both |
| 050 | [Collars, relative homology and spherical angular sections](preview/sections/8/050.lean#L26) | Theorem | Both |
| 051 | [Mixed Ricci curvature and the exterior derivative of the normal connection](preview/sections/8/051.lean#L37) | Theorem | Both |
| 052 | [Normal connection identity from the two Maxwell traces](preview/sections/8/052.lean#L56) | Theorem | Both |
| 053 | [Radial equations in Gaussian coordinates on the ordinary sheet](preview/sections/8/053.lean#L29) | Theorem | Both |
| 054 | [Joint induction for the metric and electromagnetic jets](preview/proof/TOD2_CORNER_GNC_ACTUAL_ORIGINAL_ALL_PERIODIC_JETS_STEP_R4.lean#L29) | Theorem | Both |
| 055 | [Radial and angular Einstein equations including zero surface gravity](preview/proof/TOD2_CORNER_GNC_ACTUAL_ORIGINAL_EINSTEIN_METRIC_ADVANCE_R3.lean#L27) | Theorem | Both |
| 056 | [Periodicity and the two Hodge eigenspaces in the Maxwell induction](preview/proof/TOD2_CORNER_GNC_ACTUAL_PERIODIC_MAXWELL_FIRST_UNKNOWN_R2.lean#L65) | Theorem | Both |
| 057 | [Interior, boundary and far end data for the signed degree](preview/sections/8/045.lean#L49) | Theorem | Both |
| 058 | [Every exterior orbit meets the cooriented section](preview/sections/8/046.lean#L44) | Theorem | Both |
| 059 | [Injectivity on a common domain of the reference charts](preview/sections/8/059.lean#L17) | Theorem | Both |
| 060 | [Positive degree and reference charts at a corner](preview/sections/8/060.lean#L23) | Theorem | Both |
| 249 | [Smooth time integral on a locally uniform interval](preview/proof/C30RSeatEndsSmoothWholeClock.lean#L13) | Theorem | Both |
| 250 | [Continuation of the two fields on a missing arm](preview/sections/8/250.lean#L69) | Theorem | Both |
| 251 | [Stationary normal action on the chosen arm](preview/sections/8/251.lean#L17) | Theorem | Separate |

## Section 9

[Horizon models and a common stationary time](../exterior-classification.tex#L2489-L2953) · pp. 32–38

| ID | Mathematical content | Kind | Use |
| ---: | --- | --- | --- |
| 061 | [Harmonic end chart and ADM sphere integrals](preview/proof/integration_tod3/RestActualOriginalPhysicalEndReceipt.lean#L20) | Structure | Both |
| 062 | [Rest frame and potentials with a common orientation](preview/sections/9/062.lean#L197) | Theorem | Both |
| 063 | [Invariant positive density on a periodic horizon section](preview/sections/9/063.lean#L28) | Theorem | Both |
| 064 | [Vanishing of the weighted shear and Maxwell remainders](preview/sections/9/064.lean#L29) | Theorem | Both |
| 065 | [A common time coordinate and the end charts](preview/sections/9/065.lean#L73) | Theorem | Separate |
| 066 | [Gluing the inner time coordinates to the Cartesian end](preview/sections/9/065.lean#L55) | Theorem | Both |
| 252 | [Screen equations from the electrovacuum equations](preview/proof/TOD4_DEGENERATE_END_ACTUAL_NH_SAME_ELECTROVAC_SCREEN_EQUATIONS_R4.lean#L17) | Theorem | Both |
| 253 | [Radial scaling in the near-horizon limit](preview/sections/9/253.lean#L43) | Definition | Both |
| 304 | [Scaled annular Schauder estimate at the center](preview/proof/integration_tod3/RestActualAnnularCenteredSchauder.lean#L74) | Theorem | Both |

## Section 10

[Local stationary transformations and their periods](../exterior-classification.tex#L2954-L3161) · pp. 38–40

| ID | Mathematical content | Kind | Use |
| ---: | --- | --- | --- |
| 067 | [Normalized electromagnetic and twist potentials](preview/proof/integration_tod3/StationaryActualFullyNormalizedErnst.lean#L18) | Structure | Both |
| 068 | [Existence of the normalized potentials](preview/proof/integration_tod3/StationaryActualFullyNormalizedErnst.lean#L46) | Theorem | Both |
| 069 | [Local primitives and transformations from the exterior data](preview/proof/integration_tod3/StationaryActualLocalActionFromPhysicalInput.lean#L72) | Theorem | Separate |
| 070 | [Transformation of the normalized potentials in each flow box](preview/proof/integration_tod3/StationaryActualFullyNormalizedErnst.lean#L68) | Theorem | Both |
| 071 | [Parameter family on the regular set with fixed local primitives](preview/proof/integration_tod3/StationaryActualLocalActionFromPhysicalInput.lean#L35) | Structure | Both |
| 072 | [Transformed Einstein and Maxwell equations and potential contractions](preview/proof/integration_tod3/StationaryActualLocalPhysicalOutput.lean#L34) | Definition | Both |
| 073 | [Ricci variation for the local transformation](preview/proof/integration_tod3/StationaryRicciVariation.lean#L113) | Theorem | Separate |
| 074 | [Local action in an affine coordinate box](preview/proof/integration_tod3/StationaryActualLocalActionFromPhysicalInput.lean#L53) | Theorem | Both |
| 075 | [Trace contraction in the rank-one variation](preview/proof/integration_tod3/StationaryRicciVariation.lean#L88) | Theorem | Both |
| 076 | [Divergence cancellation and the mixed exterior derivative](preview/proof/integration_tod3/StationaryRicciVariation.lean#L60) | Theorem | Both |
| 254 | [Local cover for primitives](preview/proof/TOD4_GLOBAL_PRIMITIVE_GERMS_R3.lean#L15) | Structure | Both |

## Section 11

[Horizontal geometry and the contact inequality](../exterior-classification.tex#L3162-L3522) · pp. 40–45

| ID | Mathematical content | Kind | Use |
| ---: | --- | --- | --- |
| 077 | [Contact condition in terms of the graph cone](preview/proof/C30RSeatHorizontalContactPressure.lean#L53) | Theorem | Both |
| 078 | [Passage of the cone bound to a parameter limit](preview/proof/C30RSeatHorizontalContactPressure.lean#L79) | Theorem | Both |
| 079 | [Positivity of the quadratic form at contact](preview/proof/TOD4_HORIZONTAL_CONTACT_ELIMINATION_R2.lean#L69) | Theorem | Both |
| 080 | [Quadratic divergence bound near a contact point](preview/proof/TOD4_HORIZONTAL_CONTACT_DQ_ACTUAL_BOUND_R5.lean#L54) | Theorem | Both |
| 081 | [Contact on a neighborhood in a physical chart](preview/proof/TOD4_HORIZONTAL_CONTACT_FROM_SAME_PHYSICAL_IDENTITIES_R2.lean#L14) | Theorem | Both |
| 082 | [Dichotomy for a continuous nonnegative gap on a connected set](preview/proof/TOD4_HORIZONTAL_CONTACT_GLOBAL_FROM_PHYSICAL_CHARTS_R4.lean#L41) | Theorem | Separate |
| 083 | [Local vanishing of the gap from the differential inequality](preview/proof/TOD4_HORIZONTAL_CONTACT_ACTUAL_STRONG_MINIMUM_R3.lean#L13) | Theorem | Both |
| 255 | [Magnetic field and curvature identity in a positive frame](preview/sections/11/255.lean#L32) | Theorem | Both |
| 256 | [Differential identities from the magnetic field and curvature relation](preview/proof/TOD4_HORIZONTAL_CONTACT_SLOT_R3.lean#L27) | Theorem | Both |
| 257 | [Contact flux in frame components](preview/proof/TOD4_HORIZONTAL_CONTACT_SLOT_R3.lean#L70) | Theorem | Both |
| 258 | [Horizontal bracket term in the Gauss relation](preview/proof/TOD4_HORIZONTAL_GAUSS_CONTORSION_R2.lean#L42) | Theorem | Both |
| 259 | [Scalar curvature from the horizontal Gauss identity](preview/proof/TOD4_HORIZONTAL_GAUSS_CONTORSION_R2.lean#L49) | Theorem | Both |
| 260 | [Lapse derivative in a horizontal frame](preview/proof/TOD4_HORIZONTAL_CONTACT_SLOT_R3.lean#L48) | Theorem | Separate |
| 261 | [Intrinsic Maxwell divergence from a closed two-form](preview/proof/integration_tod3/PairedFluxActualHorizontalSameDivergence.lean#L49) | Theorem | Separate |

## Section 12

[Maximal graphs on an exhaustion](../exterior-classification.tex#L3523-L4070) · pp. 45–52

| ID | Mathematical content | Kind | Use |
| ---: | --- | --- | --- |
| 084 | [Height and angular data for the original graph](preview/proof/C30RSeatSpin/ActualOriginalAngularManifoldThroughTheSameOldAndPositiveBooks.lean#L26) | Theorem | Both |
| 085 | [Inner end traces of the original untruncated graph](preview/proof/C30RSeatSpin/ActualOriginalAngularManifoldThroughTheSameOldAndPositiveBooks.lean#L568) | Theorem | Both |
| 086 | [The original graph and the positive parameter family with one time normalization](preview/proof/C30RSeatSpin/ActualOriginalAngularManifoldThroughTheSameOldAndPositiveBooks.lean#L1053) | Theorem | Both |
| 087 | [Openness for the residual on the compact base](preview/proof/C30RTod5HorizontalTrueOpenBranchR3.lean#L38) | Theorem | Both |
| 088 | [Invariance of maximality under the ambient isometry](preview/proof/C30RSeatSpin/OriginalMaximalGaugeUnderTrueAmbientRechartR2.lean#L55) | Theorem | Both |
| 262 | [Uniform angle bound on the compact filling](preview/sections/12/262.lean#L143) | Theorem | Separate |
| 263 | [Estimate at a maximum of the weighted angle](preview/sections/12/262.lean#L86) | Theorem | Both |
| 264 | [Choice of exponent in the weighted angle estimate](preview/proof/TOD4_WEIGHTED_ANGLE_R4.lean#L54) | Theorem | Both |
| 265 | [Positive maximal section from compactness on the filled graphs](preview/proof/C30RTod5TheOriginalFillingLimitsGiveOneActualMaximalSectionR3.lean#L40) | Theorem | Separate |
| 266 | [Smooth maximal limit on a receding collar](preview/sections/12/266.lean#L42) | Theorem | Separate |
| 267 | [Flux barriers for the two inner models](preview/verification/checks/Barriers.lean#L57) | Theorem | Supplement |
| 268 | [Margin in the temporal barrier](preview/verification/checks/Barriers.lean#L105) | Theorem | Supplement |

## Section 13

[Construction of the horizontally maximal section](../exterior-classification.tex#L4071-L4551) · pp. 52–57

| ID | Mathematical content | Kind | Use |
| ---: | --- | --- | --- |
| 089 | [Positive lapse and the mass bound at parameter zero](preview/proof/C30RSeatHorizontalPhysicalExhaustion.lean#L51) | Definition | Both |
| 090 | [Exclusion of an exterior with no inner ends under the horizon hypothesis](preview/proof/integration_tod3/RestActualNativeADMBookExcludesZeroEnds.lean#L20) | Theorem | Both |
| 091 | [Mass positivity from the original maximal graph and an inner end](preview/sections/13/091.lean#L22) | Theorem | Both |
| 092 | [Positive denominators throughout the parameter interval](preview/sections/13/092.lean#L23) | Theorem | Both |
| 093 | [Angle bounds on compact sets from boundary control](preview/sections/13/093.lean#L27) | Theorem | Separate |
| 094 | [The untruncated graph and inner traces in normalized time](preview/sections/13/094.lean#L23) | Theorem | Separate |
| 095 | [Shared geometric data for the two sections](preview/sections/13/095.lean#L27) | Definition | Both |
| 096 | [Existence of common data from the closed-tail hypothesis](preview/sections/13/095.lean#L167) | Theorem | Both |
| 097 | [Finite face traces and directions of reflected fields](preview/sections/13/097.lean#L21) | Definition | End estimates |
| 098 | [Both lapse functions and all derivative bounds on a degenerate cylinder](preview/sections/13/098.lean#L25) | Definition | End estimates |
| 099 | [Newton coefficient and remainders in the chosen harmonic chart](preview/sections/13/099.lean#L52) | Definition | Both |
| 100 | [Outer estimates on the same graph](preview/sections/13/099.lean#L26) | Definition | Both |
| 101 | [End estimates for a given solution and its fixed markings](preview/sections/13/101.lean#L183) | Theorem | End estimates |
| 102 | [End estimates obtained directly from the original closed-tail data](preview/sections/13/101.lean#L329) | Theorem | End estimates |
| 103 | [Stationary and angular charts at an individual transition point](preview/sections/13/103.lean#L24) | Theorem | Separate |
| 104 | [A common stationary chart for two adjacent physical patches](preview/sections/13/104.lean#L23) | Theorem | Both |
| 105 | [Matching the transition point to its angular label](preview/sections/13/104.lean#L46) | Theorem | Both |
| 106 | [Velocity in a logarithmic annulus of the original end](preview/sections/13/106.lean#L27) | Theorem | Both |
| 107 | [Transition regions of one truncation](preview/sections/13/107.lean#L32) | Theorem | Both |
| 108 | [Continuation across a positive parameter interval](preview/sections/13/108.lean#L485) | Theorem | Both |
| 109 | [Local compactness reduced to control of the inner ends](preview/sections/13/109.lean#L25) | Theorem | Both |
| 110 | [A limiting section with its jets and all inner lapse traces](preview/sections/13/110.lean#L36) | Theorem | Both |
| 111 | [Positive graph at parameter zero with the original traces](preview/sections/13/111.lean#L18) | Theorem | Both |
| 112 | [Height bounds on compact sets of the orbit space](preview/sections/13/112.lean#L270) | Theorem | Both |
| 113 | [Recentering the sequence as the parameter tends to zero](preview/sections/13/112.lean#L125) | Theorem | Both |
| 269 | [Relation between the rank-one graph equation and the rescaled metric](preview/proof/C30RSeatHorizontalRankDivergence.lean#L27) | Theorem | Both |
| 270 | [Uniform comparison on spheres from convergence of the observed lapse](preview/proof/TOD4_TOD5_GRAPH_ACTUAL_UNIFORM_COMPARISON_SPHERES_FROM_ALL_REAL_RECEDING_SAMPLES.lean#L13) | Theorem | Separate |
| 271 | [Comparison at a finite rim from a uniform estimate on reflected limits](preview/sections/13/271.lean#L206) | Theorem | Separate |
| 272 | [Algebraic margin at the two comparison boundaries](preview/verification/checks/Barriers.lean#L77) | Theorem | Supplement |
| 273 | [End estimates from the end condition on the original cut](preview/proof/C30RPaperEndEstimates.lean#L21) | Theorem | End estimates root |
| 274 | [End estimates and rigidity data from a common choice of geometric witnesses](preview/verification/checks/Joint.lean#L531) | Theorem | Supplement |
| 275 | [Separate application of the transition point lemma](preview/verification/checks/Readback.lean#L236) | Theorem | Supplement |
| 305 | [Normal component bound at a finite comparison surface](preview/sections/13/305.lean#L58) | Theorem | Both |

## Section 14

[A scalar flux comparison](../exterior-classification.tex#L4552-L4816) · pp. 57–60

| ID | Mathematical content | Kind | Use |
| ---: | --- | --- | --- |
| 114 | [Local differential comparison of the signed fluxes](preview/proof/_native_ldh_flux_15/C30RSeatFluxOriginal.lean#L44) | Theorem | Separate |
| 115 | [Two-section pairing, compact bounds and oriented boundary terms](preview/proof/_native_ldh_flux_15/C30RSeatFluxGeometricMain.lean#L70) | Theorem | Separate |
| 116 | [Decay of the integrated outer flux error](preview/proof/_native_ldh_flux_15/C30RSeatFluxActualWholeSphereOutgoingLaw.lean#L19) | Theorem | Separate |
| 117 | [Uniform lower margin of 1/48 by an affine comparison](preview/proof/integration_tod3/PairedFluxMargin.lean#L48) | Theorem | Classification |
| 118 | [The constants 75 and 195 by completing two squares](preview/proof/integration_tod3/PairedFluxDoubleSquare.lean#L38) | Theorem | Classification |
| 119 | [Scalar estimate for the mixed vector terms](preview/proof/integration_tod3/PairedFluxVScalar.lean#L65) | Theorem | Classification |
| 120 | [Vector and trace-free tensor bounds for the mixed remainder](preview/proof/integration_tod3/PairedFluxActualMargin.lean#L30) | Theorem | Classification |
| 121 | [Control of the electric term and H(t) by 75 and 195 times the common source](preview/proof/integration_tod3/PairedFluxGControl.lean#L22) | Theorem | Classification |
| 122 | [The factor 150 and coercivity on the two branches](preview/proof/integration_tod3/PairedFluxResidual.lean#L27) | Theorem | Classification |
| 123 | [Nonnegativity and control of the gradient and defect](preview/proof/integration_tod3/PairedFluxActualPhysicalBulkPrices.lean#L33) | Theorem | Classification |
| 124 | [Differential of the switching threshold](preview/proof/integration_tod3/PairedFluxActualKillingLapseDerivative.lean#L118) | Theorem | Classification |
| 125 | [Identification of this differential using the Killing equations](preview/sections/14/125.lean#L57) | Theorem | Classification |
| 126 | [Derivative of a differentiable maximum at a switch](preview/proof/integration_tod3/PairedFluxWeakSwitch.lean#L41) | Theorem | Classification |
| 127 | [Zero normal curvature flux at a finite face](preview/proof/_native_ldh_flux_15/C30RSeatFluxCompatFaceShift.lean#L15) | Theorem | Classification |
| 128 | [Vanishing normal flux of the horizontal correction](preview/proof/_native_ldh_flux_15/C30RSeatFluxCompatFaceRaise.lean#L68) | Theorem | Classification |
| 129 | [Outer ADM flux in either frame orientation](preview/proof/_native_ldh_flux_15/C30RSeatFluxParityGraph.lean#L20) | Theorem | Both |
| 130 | [Extension of the weak identity across the seam](preview/sections/14/130.lean#L35) | Theorem | Classification |
| 131 | [Weak test identities for the two orders of the sheets](preview/sections/14/131.lean#L21) | Theorem | Classification |
| 306 | [Positive weight controlling the defect for every admissible parameter](preview/proof/integration_tod3/PairedFluxDefectCoercion.lean#L22) | Theorem | Classification |
| 307 | [A common weight on the parameter interval](preview/proof/integration_tod3/PairedFluxDefectCoercion.lean#L93) | Theorem | Classification |

## Section 15

[Approximate Dirac solutions and rigidity](../exterior-classification.tex#L4817-L5090) · pp. 60–64

| ID | Mathematical content | Kind | Use |
| ---: | --- | --- | --- |
| 132 | [Weighted density of the Dirac range by the two weak Stokes identities](preview/sections/15/132.lean#L20) | Theorem | Classification |
| 133 | [Vanishing of the defect by strong convergence of the amplitude](preview/proof/integration_tod3/SpinDefectVanish.lean#L17) | Theorem | Classification |
| 134 | [Consequences of equality for the second fundamental form and fields](preview/proof/integration_tod3/SpinActualGrowingCorePairedRigidity.lean#L16) | Theorem | Classification |
| 135 | [Equality and local parallel limits on the same double](preview/sections/15/135.lean#L46) | Theorem | Classification |
| 136 | [Rigidity data used for recovery of the model](preview/sections/15/136.lean#L20) | Definition | Classification |
| 137 | [Dirac equality obtained from the original closed-tail input](preview/sections/15/137.lean#L331) | Theorem | Classification |
| 138 | [Construction of the double including the case of disjoint copies](preview/sections/15/138.lean#L17) | Definition | Both |
| 139 | [Smooth spin transitions and the triple overlap law](preview/proof/integration_tod3/SpinActualMarkedPhysicalFibre.lean#L18) | Structure | Both |
| 140 | [Spin lift from relative homology and spherical frames](preview/proof/C30RSeatSpin/OriginalPhysicalCutAndItsSmoothLiftKeepTheEntireSameADMHarmonicFrame.lean#L98) | Theorem | Separate |
| 141 | [Metric, spin and measure on the physical section](preview/sections/15/141.lean#L29) | Theorem | Separate |
| 142 | [Seed norm and Dirac residual at the distinguished end](preview/proof/C30RSeatSpin/ActualGrowingSpinor.lean#L53) | Theorem | Separate |
| 143 | [Weighted Hilbert representative and the unweighted pairing](preview/proof/integration_tod3/SpinActualWeightedDiracDuality.lean#L23) | Definition | Classification |
| 144 | [Smooth harmonic representative of the annihilator](preview/proof/integration_tod3/SpinActualMarkedGlobalSmoothNull.lean#L94) | Theorem | Classification |
| 145 | [Limit of the regularized integral with expanding cutoffs](preview/proof/integration_tod3/SpinActualMarkedVanishingCutoff.lean#L51) | Theorem | Classification |
| 146 | [First derivative identity for the squared norm](preview/proof/integration_tod3/SpinActualNativeSmoothAmplitudeObservation.lean#L49) | Theorem | Classification |
| 147 | [Vanishing along a ray by angular integration and growth](preview/proof/integration_tod3/SpinActualWeightedRayExcludesParallelAmplitude.lean#L79) | Theorem | Classification |
| 148 | [Propagation of zero along interior paths](preview/proof/integration_tod3/SpinActualOpenHalfAmplitudePropagation.lean#L14) | Theorem | Classification |
| 149 | [Vanishing of the global annihilator by the two half-space identities](preview/proof/integration_tod3/SpinActualDoubleSameAnnihilatorZero.lean#L22) | Theorem | Classification |
| 150 | [Growth coefficient on the reflected ray](preview/sections/15/150.lean#L116) | Theorem | Classification |
| 151 | [Radial measure comparison for density and normalization](preview/sections/15/151.lean#L22) | Theorem | Classification |
| 152 | [Approximate Dirac solutions with the two scalar error bounds](preview/sections/15/152.lean#L21) | Theorem | Classification |
| 153 | [Agreement of the sequence with the seed near infinity](preview/proof/integration_tod3/SpinActualGrowingSameSequenceTrace.lean#L62) | Theorem | Classification |
| 154 | [Control of the geometric defect and the modified connection along the sequence](preview/sections/15/154.lean#L25) | Theorem | Classification |
| 155 | [Local parallel spinor nonzero at the center](preview/proof/integration_tod3/RecoveryActualSameManifoldDevelopsFromLocalImprovedSpin.lean#L19) | Structure | Classification |
| 156 | [Field vanishing followed by the local modified parallel limit](preview/sections/15/156.lean#L67) | Theorem | Classification |
| 157 | [Electric field as the gradient of the logarithm of the potential plus lapse](preview/sections/15/157.lean#L100) | Theorem | Classification |
| 158 | [Recovery of the gradient and the zero second fundamental form](preview/sections/15/157.lean#L26) | Theorem | Classification |
| 159 | [Smooth spin lift of the frame atlas from a singular cochain](preview/sections/15/159.lean#L135) | Theorem | Both |
| 160 | [Compatibility of this lift with the ADM frame](preview/proof/C30RSeatSpin/OriginalPhysicalCutAndItsSmoothLiftKeepTheEntireSameADMHarmonicFrame.lean#L37) | Theorem | Both |
| 161 | [Growing seed with prescribed support and asymptotic germ](preview/proof/integration_tod3/SpinActualMarkedGrowingSeedConstruction.lean#L113) | Theorem | Classification |
| 162 | [Seed amplitude and Dirac residual in the same conformal frame](preview/proof/integration_tod3/SpinActualMarkedGrowingNativeDiracReceipt.lean#L52) | Theorem | Classification |
| 163 | [Compactly supported tests for the annihilator](preview/sections/15/163.lean#L32) | Theorem | Classification |
| 276 | [Lichnerowicz identity in the normal frame](preview/proof/integration_tod3/SpinLichnerowiczJet.lean#L35) | Theorem | Separate |
| 308 | [Regularized energy identity from the Dirac current](preview/proof/integration_tod3/SpinActualRealPairCurvatureEnergy.lean#L44) | Theorem | Classification |
| 309 | [Curvature contraction in the spin representation](preview/proof/integration_tod3/SpinActualRealPairCurvatureEnergy.lean#L14) | Theorem | Classification |
| 310 | [Intrinsic unweighted spin energy identity](preview/proof/integration_tod3/SpinActualNativeArbitraryNormCurrent.lean#L93) | Theorem | Classification |
| 311 | [The global primitive in a stationary chart when the horizontal curvature vanishes](preview/proof/integration_tod3/ActualPeriodElimination.lean#L51) | Theorem | Separate |

## Section 16

[Recovery of the exterior and the Maxwell field](../exterior-classification.tex#L5091-L5434) · pp. 64–68

| ID | Mathematical content | Kind | Use |
| ---: | --- | --- | --- |
| 164 | [Developing map onto a punctured space with distinct centers](preview/proof/integration_tod3/RecoveryActualFinitePhysicalEndsConstructAllPuncturesForTheSameAtlas.lean#L58) | Theorem | Separate |
| 165 | [Finite pole expansion after passage to the Green limits](preview/proof/integration_tod3/RecoveryActualGreenPoleLimit.lean#L62) | Theorem | Separate |
| 166 | [One-pole Majumdar–Papapetrou matching implies extremal Reissner–Nordström matching](preview/sections/16/166.lean#L43) | Theorem | Classification |
| 167 | [Recovery of the two families on the same geometry](preview/sections/15/136.lean#L34) | Theorem | Classification |
| 168 | [Transport of the mass, charges and end count to the original exterior](preview/sections/16/168.lean#L78) | Theorem | Classification |
| 169 | [End count and individual charges in the global multicenter chart](preview/proof/TOD2_FORWARD_MP_ACTUAL_ALL_TRUE_ORBIT_ENDS_AND_CENTER_CHARGES_FROM_ANY_MATCHED_H_M16.lean#L23) | Theorem | Classification |
| 170 | [One duality angle for the flux at infinity and the center fluxes](preview/proof/TOD2_FORWARD_MP_ACTUAL_SAME_DUAL_GIVES_LITERAL_ORIGINAL_AND_ALL_LABEL_CHARGES_M15.lean#L20) | Theorem | Classification |
| 171 | [Uniqueness of the positive time normalization at the chosen end](preview/sections/16/171.lean#L61) | Theorem | Separate |
| 172 | [Comparison of orientations on a connected open set](preview/proof/integration_tod3/RecoveryActualTwoRealHodgeChoicesDifferByOneGlobalSignEvenAtZeros.lean#L20) | Theorem | Classification |
| 173 | [Constant sign relating the two physical Hodge duals](preview/proof/integration_tod3/RecoveryActualTwoRealHodgeChoicesDifferByOneGlobalSignEvenAtZeros.lean#L58) | Theorem | Classification |
| 174 | [Flat development from the local parallel spinors](preview/proof/integration_tod3/RecoveryActualSameManifoldDevelopsFromLocalImprovedSpin.lean#L74) | Theorem | Classification |
| 175 | [Surjectivity and injectivity of the developing map](preview/proof/integration_tod3/RecoveryProperDeveloping.lean#L63) | Theorem | Classification |
| 176 | [Homeomorphism on the punctured target](preview/proof/integration_tod3/RecoveryActualPuncturedHomeomorphism.lean#L56) | Theorem | Classification |
| 177 | [Separation of the punctures and exclusion of interior preimages](preview/proof/integration_tod3/RecoveryActualCylindersAllPunctures.lean#L18) | Theorem | Classification |
| 178 | [Smooth inverse of the punctured developing map](preview/proof/integration_tod3/RecoveryActualPuncturedDevelopmentGetsNativeSmoothMarking.lean#L39) | Theorem | Classification |
| 179 | [Unit stationary normalization on the original far spheres](preview/sections/16/171.lean#L18) | Theorem | Both |
| 180 | [Positivity of the pole residues from the inner flux and mean value](preview/proof/integration_tod3/RecoveryActualMPInnerGradient.lean#L12) | Theorem | Classification |
| 181 | [Green representation as a sum of positive poles](preview/proof/integration_tod3/RecoveryActualMPGreenRepresentation.lean#L17) | Theorem | Classification |
| 182 | [Centers, coefficients and fluxes determined by the physical lapse](preview/proof/integration_tod3/RecoveryActualTrueFlatPuncturesGiveThePublishedMPCentersAndScalar.lean#L54) | Theorem | Classification |
| 183 | [Asymptotic affine control and positive Jacobian of the development](preview/proof/integration_tod3/RecoveryActualSamePremodelADMSeedForUnivalentCovering.lean#L19) | Theorem | Classification |
| 277 | [Metric on the Kerr–Newman model](preview/proof/MODEL_FOUNDATION_R3.lean#L44) | Definition | Classification |
| 278 | [Electric two-form of unit charge in the model frame](preview/proof/MODEL_FOUNDATION_R3.lean#L76) | Definition | Classification |
| 279 | [Potential of the Majumdar–Papapetrou metric](preview/proof/MODEL_FOUNDATION_R3.lean#L104) | Definition | Classification |
| 280 | [Metric of the Majumdar–Papapetrou model](preview/proof/MODEL_FOUNDATION_R3.lean#L107) | Definition | Classification |
| 281 | [Maxwell field of the Majumdar–Papapetrou model](preview/proof/MODEL_FOUNDATION_R3.lean#L115) | Definition | Classification |
| 312 | [Spatial derivatives of the static lapse](preview/sections/16/312.lean#L41) | Theorem | Separate |
| 313 | [Harmonic equation in the positive static chart](preview/sections/16/313.lean#L11) | Theorem | Separate |
| 314 | [Time and orbit point in the product chart](preview/sections/16/314.lean#L46) | Theorem | Separate |
| 315 | [Vanishing Hessian implies a parallel electric gradient](preview/sections/16/315.lean#L53) | Theorem | Classification |
| 316 | [Development and parallel electric field in the non-Majumdar–Papapetrou branch](preview/sections/16/316.lean#L106) | Theorem | Classification |
| 317 | [From the round cylinder data to the Kerr–Newman family](preview/sections/16/317.lean#L36) | Theorem | Separate |
| 318 | [Kerr–Newman metric in the nonpolar cylinder chart](preview/sections/16/318.lean#L18) | Theorem | Classification |
| 319 | [Self-dual electromagnetic field in the cylinder chart](preview/sections/16/319.lean#L16) | Theorem | Classification |

## Section 17

[Realization of the classified exteriors](../exterior-classification.tex#L5435-L5644) · pp. 68–70

| ID | Mathematical content | Kind | Use |
| ---: | --- | --- | --- |
| 184 | [Realization of all admissible dyonic Kerr–Newman parameters](preview/sections/17/184.lean#L216) | Theorem | Classification |
| 185 | [Realization of any positive configuration of at least two distinct centers](preview/sections/17/185.lean#L224) | Theorem | Classification |
| 186 | [Both realizations with compact remainders on the original cuts](preview/sections/1/002.lean#L34) | Theorem | Classification |
| 187 | [Positive orientation of the Cartesian frame](preview/proof/TOD2_REALIZATION_KN_ACTUAL_PUBLIC_FULL_CARTESIAN_POSITIVE_FRAME_R3.lean#L19) | Theorem | Classification |
| 188 | [Frame independence of the Hodge star](preview/proof/TOD2_REALIZATION_KN_ACTUAL_PUBLIC_STAR_IN_ANY_POSITIVE_FRAME_R6.lean#L60) | Theorem | Classification |
| 189 | [Kerr–Newman metric and electromagnetic components in one frame](preview/proof/TOD2_REALIZATION_KN_ACTUAL_PUBLIC_STAR_EQUALS_NATIVE_MAGNETIC_PENCIL_R3_M5.lean#L19) | Theorem | Classification |
| 190 | [The signed axial integral gives angular momentum Ma](preview/proof/TOD2_KN_MODEL_CALIBRATION_PUBLISHED_MOMENT_M6.lean#L49) | Theorem | Classification |
| 191 | [One duality convention for the distant and small spheres](preview/proof/TOD2_REALIZATION_MP_ACTUAL_FAR_AND_INNER_PUBLISHED_CHARGES_SAME_FIELD_R15.lean#L17) | Theorem | Classification |
| 192 | [Normalization of the angular directions on the coordinate sphere](preview/proof/TOD2_REALIZATION_ACTUAL_COORDINATE_SPHERE_TRUE_ANGULAR_COLUMNS_R3.lean#L45) | Theorem | Classification |
| 282 | [Matching data returned by a multicenter realization](preview/proof/CLASSIFICATION_TARGET_G_R2.lean#L285) | Definition | Classification |
| 283 | [Matching data returned by a dyonic realization](preview/proof/CLASSIFICATION_TARGET_G_R2.lean#L299) | Definition | Classification |
| 284 | [Realization in terms of mass, spin and the pair of charges](preview/verification/checks/Readback.lean#L136) | Theorem | Supplement |
| 285 | [Realization in terms of the individual center data](preview/verification/checks/Readback.lean#L157) | Theorem | Supplement |

## Section 18

[Inner ends and components of the future horizon](../exterior-classification.tex#L5645-L5778) · pp. 70–71

| ID | Mathematical content | Kind | Use |
| ---: | --- | --- | --- |
| 286 | [Persistence of a positive gap](preview/verification/checks/Coverage.lean#L22) | Theorem | Supplement |
| 287 | [Continuation on a transverse disk](preview/verification/checks/Coverage.lean#L63) | Theorem | Supplement |
| 288 | [First exit for a continuous signed gap](preview/verification/checks/Coverage.lean#L87) | Theorem | Supplement |
| 289 | [Component count for a disjoint covering by connected open sets](preview/verification/checks/Coverage.lean#L111) | Theorem | Supplement |

## Section 19

[Extending the coordinate representative inward](../exterior-classification.tex#L5779-L5881) · pp. 72–73

| ID | Mathematical content | Kind | Use |
| ---: | --- | --- | --- |
| 290 | [Domain associated with the full coordinate representative](preview/verification/checks/Representative.lean#L22) | Definition | Supplement |
| 291 | [Inclusion of the distant-tail domain](preview/verification/checks/Representative.lean#L25) | Theorem | Supplement |
| 292 | [Equality under pairwise communication up to stationary translation](preview/verification/checks/Representative.lean#L31) | Theorem | Supplement |
| 293 | [Radial bounds from the model cone](preview/verification/checks/Representative.lean#L57) | Theorem | Supplement |
| 294 | [Scalar obstruction to crossing a root outwards](preview/verification/checks/Representative.lean#L94) | Theorem | Supplement |
| 295 | [Rate estimate for the proposed Cauchy time](preview/verification/checks/Representative.lean#L135) | Theorem | Supplement |
| 296 | [Algebraic witness at radius three halves](preview/verification/checks/Representative.lean#L147) | Theorem | Supplement |

## Section A

[Interior estimates for scalar equations](../exterior-classification.tex#L5882-L6096) · pp. 73–75

| ID | Mathematical content | Kind | Use |
| ---: | --- | --- | --- |
| 193 | [Lower bound for a weak supersolution on a smaller ball](preview/proof/TOD4_GRAPH_APPENDIX_QUANTITATIVE_WEAK_PHASE_R4.lean#L11) | Theorem | Both |
| 194 | [Uniform interior Hölder estimate for a linear equation](preview/proof/TOD4_GRAPH_APPENDIX_ACTUAL_LOCAL_LINEAR_DATA.lean#L28) | Theorem | Both |
| 195 | [Interior second derivatives and Hölder bounds for the quasilinear solution](preview/proof/TOD4_GRAPH_APPENDIX_ACTUAL_QUASILINEAR_SAME_HOLDER_HESSIAN.lean#L15) | Theorem | Both |
| 320 | [Classical differentiability from the local Hölder bounds](preview/proof/TOD4_SCHAUDER_ACTUAL_HOLDER_AFFINE_RETURN_R4.lean#L22) | Theorem | Both |
| 321 | [Absorption of the Hessian term in the normalized Schauder estimate](preview/proof/TOD4_SCHAUDER_ACTUAL_NORMALIZED_SMOOTH_ABSORBED_R2.lean#L15) | Theorem | Both |
