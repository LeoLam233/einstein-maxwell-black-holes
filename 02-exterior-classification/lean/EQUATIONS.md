# Equations in Paper II

[Proof guide](PAPER.md) · [Declaration index](DECLARATIONS.md) · [Manuscript](../exterior-classification.pdf)

Each equation number links to the display in the manuscript source. The last column links to the relevant Lean declarations. **Input**, **definition** and **model** locate the mathematical objects. **Identity** and **estimate** identify the calculation or bound stated in the last column. **Local step** gives one part of a display or an argument under explicit premises. **Application** points to the result using the calculation, which may have a different formulation.

## 1. The exterior classification problem

| Equation | Page | Subject | Scope | Lean reference |
| --- | ---: | --- | --- | --- |
| [(1.1)](../exterior-classification.tex#L133-L138) | 2 | Stationary source-free fields | Input | [Equations in all charts](preview/proof/INPUT_FOUNDATION.lean#L21), [Ricci tensor and Maxwell stresses](preview/proof/EINSTEIN_MAXWELL.lean#L23), [flow invariance](preview/proof/INPUT_FOUNDATION.lean#L233). |
| [(1.2)](../exterior-classification.tex#L146-L149) | 2 | Decay of the spatial metric and second fundamental form | Input | [Derivative bounds](preview/proof/INPUT_FOUNDATION.lean#L34) in the [original spatial chart](preview/proof/INPUT_FOUNDATION.lean#L190). |
| [(1.3)](../exterior-classification.tex#L217-L224) | 3 | Majumdar–Papapetrou exterior | Model | [Harmonic function](preview/proof/MODEL_FOUNDATION_R3.lean#L104), [metric](preview/proof/MODEL_FOUNDATION_R3.lean#L107), [two-form](preview/proof/MODEL_FOUNDATION_R3.lean#L115) and [matching with one angle](preview/proof/MODEL_FOUNDATION_R3.lean#L237). |

## 2. Normalization at an asymptotically flat end

| Equation | Page | Subject | Scope | Lean reference |
| --- | ---: | --- | --- | --- |
| [(2.1)](../exterior-classification.tex#L355-L360) | 5 | Killing transport bounds | Estimate | [Pointwise transport](preview/proof/TOD2_NORM_GLOBAL_KID_ACTUAL_POINT_TRANSPORT_R15.lean#L23) and [control of the limit](preview/proof/TOD2_NORM_ORIGINAL_KILLING_FULL_O2_R2.lean#L19). |
| [(2.2)](../exterior-classification.tex#L404-L409) | 5 | Lapse decomposition at a candidate null end | Application | The [dichotomy](preview/proof/TOD2_NORM_ACTUAL_NULL_OR_TIMELIKE_ORIGINAL_R3.lean#L54) identifies the alternative used in the contradiction. |
| [(2.3)](../exterior-classification.tex#L411-L413) | 5 | Gradient of the stationary norm | Local step | The [square-root bound on a line](preview/proof/TOD2_NORM_POSITIVE_LAPSE_TAYLOR_R5.lean#L47) uses nonnegativity and a second derivative estimate. |
| [(2.4)](../exterior-classification.tex#L461-L465) | 6 | Electromagnetic potentials and twist | Application | The [normalized potential data](preview/proof/integration_tod3/StationaryActualFullyNormalizedErnst.lean#L18) record the differential identities. |
| [(2.5)](../exterior-classification.tex#L482-L488) | 6 | Planar twist decomposition | Local step | [Transverse gradient](preview/proof/TOD2_NORM_ACTUAL_TRANSVERSE_VERTICAL_PRICE_IDENTITY_R3.lean#L42) and [planar Maxwell estimates](preview/proof/TOD2_NORM_SAME_PLANE_POSITIVE_LAPSE_L2_ROWS.lean#L32) in the [null-limit exclusion](preview/proof/TOD2_NORM_ACTUAL_EVENTUAL_STRICT_TIMELIKE_FROM_STOKES_R7.lean#L25). |

## 3. Finite area flux and regularity of the horizon sheets

| Equation | Page | Subject | Scope | Lean reference |
| --- | ---: | --- | --- | --- |
| [(3.1)](../exterior-classification.tex#L813-L816) | 10 | Flux in a graph chart | Application | The integrated [test flux bound](preview/proof/TOD6_ACTUAL_FINITE_DISTRIBUTION_CAP.lean#L26) uses the null graph calculation. |
| [(3.2)](../exterior-classification.tex#L848-L852) | 11 | Variation along the null rays | Application | [Finite-time estimate](preview/proof/TOD6_ACTUAL_FINITE_DISTRIBUTION_CAP.lean#L26) and [limit with fixed support](preview/proof/TOD6_ACTUAL_LIMIT_DISTRIBUTION_CAP.lean#L20). |
| [(3.3)](../exterior-classification.tex#L861-L863) | 11 | Total area bound | Estimate | [Bound for test functions by the sphere area](preview/proof/TOD6_ACTUAL_FINITE_DISTRIBUTION_CAP.lean#L26). |

## 4. Exterior wedges at the intersection of the horizons

| Equation | Page | Subject | Scope | Lean reference |
| --- | ---: | --- | --- | --- |
| [(4.1)](../exterior-classification.tex#L1004-L1006) | 13 | Equation for the graph Hessian | Identity | [Hessian as a function of the first jet](preview/proof/TOD6_HORIZON_ACTUAL_CORNER_PHYSICAL_HESSIAN_SMOOTH_JET_RHS_R4.lean#L18). |
| [(4.2)](../exterior-classification.tex#L1010-L1012) | 13 | Hessians of the two sheets and their difference | Estimate | [Difference estimate](preview/proof/TOD2_WEDGE_TRUE_GAP_PRICE_R3.lean#L79) in the fixed graph coordinates. |
| [(4.3)](../exterior-classification.tex#L1018-L1021) | 13 | Taylor bounds for the gap | Local step | [Value remainder along a segment](preview/proof/TOD6_HORIZON_ACTUAL_CORNER_GAP_TAYLOR_FROM_HESSIAN_R3.lean#L13) under the Hessian estimate. |

## 5. Excluding additional initial ends from the exterior

| Equation | Page | Subject | Scope | Lean reference |
| --- | ---: | --- | --- | --- |
| [(5.1)](../exterior-classification.tex#L1161-L1164) | 15 | Planar projection | Application | [Finiteness of projected area](preview/proof/TOD6_OTHER_END_ACTUAL_ORIGINAL_COMPONENT_FINITE_PROJECTED_AREA_COFINAL_R4.lean#L23) is the conclusion used to exclude other ends. |
| [(5.2)](../exterior-classification.tex#L1242-L1244) | 16 | Normal derivative along the cut | Local step | The [coordinate estimate](preview/proof/TOD6_OTHER_END_ACTUAL_CARTESIAN_NORMAL_DERIVATIVE_PRICE_R2.lean#L14) takes the Weingarten identity as a premise. |
| [(5.3)](../exterior-classification.tex#L1334-L1336) | 17 | Two null directions and the stationary field | Application | [Boundedness of the other-end intersection](preview/sections/5/033.lean#L14) uses the two-direction contradiction. |

## 6. Compact invariant sets of null generators

| Equation | Page | Subject | Scope | Lean reference |
| --- | ---: | --- | --- | --- |
| [(6.1)](../exterior-classification.tex#L1417-L1419) | 18 | Generator and exterior derivative of the connection form | Application | The [compact invariant set exclusion](preview/sections/6/039.lean#L16) is the use of this tube calculation. |

## 8. The stationary quotient and all its inner ends

| Equation | Page | Subject | Scope | Lean reference |
| --- | ---: | --- | --- | --- |
| [(8.1)](../exterior-classification.tex#L1921-L1923) | 25 | Stationary time by integration | Local step | [Smooth dependence of a time integral](preview/proof/C30RSeatEndsSmoothWholeClock.lean#L13) after the tails have been fixed. |
| [(8.2)](../exterior-classification.tex#L1941-L1943) | 25 | Degree of the orbit projection | Application | [Signed degree data](preview/sections/8/045.lean#L49) and [coverage of every orbit](preview/sections/8/046.lean#L44). |
| [(8.3)](../exterior-classification.tex#L2063-L2066) | 27 | Gaussian null metric | Input | [Periodic data and the all-order conclusion](preview/proof/TOD2_CORNER_GNC_ACTUAL_ORIGINAL_PERIODIC_ALL_RADIAL_JETS_R2.lean#L13) in the original coordinates. |
| [(8.4)](../exterior-classification.tex#L2151-L2154) | 28 | Regular coordinates near the corner | Application | [Continuation of the two fields](preview/sections/8/250.lean#L69) on a missing arm. |
| [(8.5)](../exterior-classification.tex#L2346-L2348) | 30 | Normal action on a quadrant | Application | [Normal action on the specified arm](preview/sections/8/251.lean#L17) before reparametrization. |
| [(8.6)](../exterior-classification.tex#L2361-L2363) | 30 | Connection law for the normal multiplier | Application | The [stationary action](preview/sections/8/251.lean#L17) and [corner charts](preview/sections/8/060.lean#L23) locate the use of the connection law. |

## 9. Horizon models and a common stationary time

| Equation | Page | Subject | Scope | Lean reference |
| --- | ---: | --- | --- | --- |
| [(9.1)](../exterior-classification.tex#L2611-L2618) | 33 | Equations on the degenerate horizon | Identity | [Screen equations from the Einstein–Maxwell equations](preview/proof/TOD4_DEGENERATE_END_ACTUAL_NH_SAME_ELECTROVAC_SCREEN_EQUATIONS_R4.lean#L17). |
| [(9.2)](../exterior-classification.tex#L2677-L2680) | 34 | Positive density and shear | Application | [Invariant density](preview/sections/9/063.lean#L28) and [vanishing of the shear and field remainders](preview/sections/9/064.lean#L29). |
| [(9.3)](../exterior-classification.tex#L2722-L2728) | 35 | Near-horizon limit | Local step | The [radial rescaling condition](preview/sections/9/253.lean#L43) specifies the derivative estimates used with the end model. |
| [(9.4)](../exterior-classification.tex#L2867-L2874) | 36 | Rest-frame expansion | Application | [Harmonic coordinates and sphere integrals](preview/proof/integration_tod3/RestActualOriginalPhysicalEndReceipt.lean#L20), [scaled interior estimate](preview/proof/integration_tod3/RestActualAnnularCenteredSchauder.lean#L74) and [rest mass](preview/proof/CLASSIFICATION_TARGET_G_R2.lean#L198). |

## 10. Local stationary transformations and their periods

| Equation | Page | Subject | Scope | Lean reference |
| --- | ---: | --- | --- | --- |
| [(10.1)](../exterior-classification.tex#L2984-L2989) | 38 | Closed forms | Application | [Potential equations and normalization](preview/proof/integration_tod3/StationaryActualFullyNormalizedErnst.lean#L18) and [existence of the potentials](preview/proof/integration_tod3/StationaryActualFullyNormalizedErnst.lean#L46). |
| [(10.2)](../exterior-classification.tex#L2998-L3004) | 38 | Parameter family for the transformation | Definition | [Parameter family](preview/proof/integration_tod3/StationaryActualLocalActionFromPhysicalInput.lean#L35) and [transformed fields](preview/proof/integration_tod3/StationaryActualLocalPhysicalOutput.lean#L34). |
| [(10.3)](../exterior-classification.tex#L3008-L3010) | 38 | Local primitive | Application | [The choice on each flow box](preview/proof/integration_tod3/StationaryActualFullyNormalizedErnst.lean#L68) used for the exterior data. |
| [(10.4)](../exterior-classification.tex#L3020-L3029) | 38 | Transformed metric and Maxwell fields | Application | [Regularity condition on the family](preview/proof/integration_tod3/StationaryActualLocalActionFromPhysicalInput.lean#L35) and [two-field equations at a point](preview/proof/integration_tod3/StationaryActualLocalPhysicalOutput.lean#L34). |
| [(10.5)](../exterior-classification.tex#L3048-L3051) | 39 | Transformed Killing form | Local step | [Contractions of the transformed fields](preview/proof/integration_tod3/StationaryActualLocalPhysicalOutput.lean#L34) identify the potentials. |
| [(10.6)](../exterior-classification.tex#L3092-L3095) | 39 | Ricci variation | Identity | [Local variation](preview/proof/integration_tod3/StationaryRicciVariation.lean#L113), [trace contraction](preview/proof/integration_tod3/StationaryRicciVariation.lean#L88) and [divergence cancellation](preview/proof/integration_tod3/StationaryRicciVariation.lean#L60). |

## 11. Horizontal geometry and the contact inequality

| Equation | Page | Subject | Scope | Lean reference |
| --- | ---: | --- | --- | --- |
| [(11.1)](../exterior-classification.tex#L3192-L3198) | 40 | Horizontal lifts | Application | The [bracket contraction](preview/proof/TOD4_HORIZONTAL_GAUSS_CONTORSION_R2.lean#L42) is used in the horizontal Gauss equation. |
| [(11.2)](../exterior-classification.tex#L3202-L3205) | 41 | Metric on horizontal vectors | Application | [Graph equation in the rescaled metric](preview/proof/C30RSeatHorizontalRankDivergence.lean#L27) uses the rank-one modification. |
| [(11.3)](../exterior-classification.tex#L3216-L3219) | 41 | Curvature of the horizontal distribution | Local step | [Frame contraction](preview/proof/TOD4_HORIZONTAL_GAUSS_CONTORSION_R2.lean#L42) and the [zero-curvature specialization](preview/proof/integration_tod3/ActualPeriodElimination.lean#L51). |
| [(11.4)](../exterior-classification.tex#L3226-L3229) | 41 | Spatial and time parts of the primitive | Local step | [Primitive in a stationary chart](preview/proof/integration_tod3/ActualPeriodElimination.lean#L51) after the spatial curvature vanishes. |
| [(11.5)](../exterior-classification.tex#L3248-L3255) | 41 | Scalar variables | Application | The [potential identities](preview/proof/TOD4_HORIZONTAL_CONTACT_SLOT_R3.lean#L27) use these frame variables. |
| [(11.6)](../exterior-classification.tex#L3259-L3265) | 41 | Derivatives of the potentials | Local step | [Frame identities](preview/proof/TOD4_HORIZONTAL_CONTACT_SLOT_R3.lean#L27) for the combined derivatives. |
| [(11.7)](../exterior-classification.tex#L3269-L3272) | 41 | Magnetic curvature relation and potential derivatives | Identity | [Curvature relation](preview/sections/11/255.lean#L32) followed by [the two derivatives](preview/proof/TOD4_HORIZONTAL_CONTACT_SLOT_R3.lean#L27). |
| [(11.8)](../exterior-classification.tex#L3305-L3309) | 42 | Projected connection | Application | [Bracket term](preview/proof/TOD4_HORIZONTAL_GAUSS_CONTORSION_R2.lean#L42) and [scalar curvature calculation](preview/proof/TOD4_HORIZONTAL_GAUSS_CONTORSION_R2.lean#L49) in the horizontal frame. |
| [(11.9)](../exterior-classification.tex#L3314-L3317) | 42 | Acceleration and divergence of the shift | Application | The acceleration term enters the [contact flux](preview/proof/TOD4_HORIZONTAL_CONTACT_SLOT_R3.lean#L70). |
| [(11.10)](../exterior-classification.tex#L3330-L3332) | 42 | Lapse derivative | Identity | [Derivative in frame components](preview/proof/TOD4_HORIZONTAL_CONTACT_SLOT_R3.lean#L48). |
| [(11.11)](../exterior-classification.tex#L3377-L3380) | 43 | Divergence of the lapse times acceleration | Application | The [divergence inequality near contact](preview/proof/TOD4_HORIZONTAL_CONTACT_DQ_ACTUAL_BOUND_R5.lean#L54) uses the resulting quadratic expression. |
| [(11.12)](../exterior-classification.tex#L3383-L3388) | 43 | Divergences of the electromagnetic fields | Local step | [Intrinsic divergence identity](preview/proof/integration_tod3/PairedFluxActualHorizontalSameDivergence.lean#L49) for a closed two-form. |
| [(11.13)](../exterior-classification.tex#L3401-L3409) | 43 | Contact equation | Local step | [Flux identity](preview/proof/TOD4_HORIZONTAL_CONTACT_SLOT_R3.lean#L70) and [quadratic bound for the divergence](preview/proof/TOD4_HORIZONTAL_CONTACT_DQ_ACTUAL_BOUND_R5.lean#L54). |
| [(11.14)](../exterior-classification.tex#L3428-L3436) | 43 | Quadratic form at a zero | Estimate | [Strict positivity for a nonzero tuple](preview/proof/TOD4_HORIZONTAL_CONTACT_ELIMINATION_R2.lean#L69) under the frame constraints. |
| [(11.15)](../exterior-classification.tex#L3516-L3521) | 44 | Horizontal scalar curvature | Identity | [Algebraic scalar contraction](preview/proof/TOD4_HORIZONTAL_GAUSS_CONTORSION_R2.lean#L49) from the Gauss relation and [bracket term](preview/proof/TOD4_HORIZONTAL_GAUSS_CONTORSION_R2.lean#L42). |

## 12. Maximal graphs on an exhaustion

| Equation | Page | Subject | Scope | Lean reference |
| --- | ---: | --- | --- | --- |
| [(12.1)](../exterior-classification.tex#L3553-L3556) | 45 | Falloff of the stationary family | Application | [Rest-frame data](preview/proof/integration_tod3/RestActualOriginalPhysicalEndReceipt.lean#L20) in the [family with normalized time](preview/proof/C30RSeatSpin/ActualOriginalAngularManifoldThroughTheSameOldAndPositiveBooks.lean#L1053). |
| [(12.2)](../exterior-classification.tex#L3675-L3679) | 47 | Principal symbol of the graph equation | Application | The [openness argument](preview/proof/C30RTod5HorizontalTrueOpenBranchR3.lean#L38) uses the linearized equation on the compact base. |
| [(12.3)](../exterior-classification.tex#L3799-L3802) | 48 | Small-graph estimate | Local step | [Quasilinear regularity](preview/proof/TOD4_GRAPH_APPENDIX_ACTUAL_QUASILINEAR_SAME_HOLDER_HESSIAN.lean#L15) and [absorption in the Hessian estimate](preview/proof/TOD4_SCHAUDER_ACTUAL_NORMALIZED_SMOOTH_ABSORBED_R2.lean#L15). |
| [(12.4)](../exterior-classification.tex#L3994-L3996) | 51 | Outer height and derivative bounds | Application | [Original graph data](preview/proof/C30RSeatSpin/ActualOriginalAngularManifoldThroughTheSameOldAndPositiveBooks.lean#L26) and [traces of the same untruncated graph](preview/proof/C30RSeatSpin/ActualOriginalAngularManifoldThroughTheSameOldAndPositiveBooks.lean#L568). |

## 13. Construction of the horizontally maximal section

| Equation | Page | Subject | Scope | Lean reference |
| --- | ---: | --- | --- | --- |
| [(13.1)](../exterior-classification.tex#L4122-L4125) | 52 | Mass integral for the original graph | Application | The [mass positivity argument](preview/sections/13/091.lean#L22) needs an inner end, supplied by [exclusion of the empty case](preview/proof/integration_tod3/RestActualNativeADMBookExcludesZeroEnds.lean#L20). |
| [(13.2)](../exterior-classification.tex#L4163-L4169) | 53 | Rank-one change and rescaling | Local step | [Divergence relation](preview/proof/C30RSeatHorizontalRankDivergence.lean#L27) identifying the rescaled graph equation. |
| [(13.3)](../exterior-classification.tex#L4179-L4182) | 53 | Lapses in the rescaled metrics | Local step | [Algebraic contact criterion](preview/proof/C30RSeatHorizontalContactPressure.lean#L53) and [passage to a limit](preview/proof/C30RSeatHorizontalContactPressure.lean#L79). |
| [(13.4)](../exterior-classification.tex#L4203-L4206) | 53 | Comparison of the two time covectors | Application | [Continuation over the positive parameter range](preview/sections/13/108.lean#L485) uses time comparisons. |
| [(13.5)](../exterior-classification.tex#L4239-L4243) | 54 | Angular metric on the cylinder | Application | [Cylindrical estimates at a degenerate end](preview/sections/13/098.lean#L25) use this model. |
| [(13.6)](../exterior-classification.tex#L4279-L4282) | 54 | Comparison spheres | Local step | [Convergence criterion](preview/proof/TOD4_TOD5_GRAPH_ACTUAL_UNIFORM_COMPARISON_SPHERES_FROM_ALL_REAL_RECEDING_SAMPLES.lean#L13) and [uniform comparison from reflected limits](preview/sections/13/271.lean#L206). |
| [(13.7)](../exterior-classification.tex#L4373-L4375) | 55 | Upper bound for the rescaled lapse | Estimate | [Conversion to the cone inequality](preview/proof/C30RSeatHorizontalContactPressure.lean#L53) and [boundary margins](preview/verification/checks/Barriers.lean#L77). |
| [(13.8)](../exterior-classification.tex#L4442-L4448) | 56 | Cylindrical asymptotics | Estimate | [Both lapses and the field estimates](preview/sections/13/098.lean#L25) in the [simultaneous end theorem](preview/proof/C30RPaperEndEstimates.lean#L21). |
| [(13.9)](../exterior-classification.tex#L4466-L4469) | 56 | Leading harmonic data | Estimate | [Newton coefficient and derivative bounds on the remainder](preview/sections/13/099.lean#L52). |
| [(13.10)](../exterior-classification.tex#L4540-L4547) | 57 | Outer data on the horizontal section | Estimate | [The outer estimates](preview/sections/13/099.lean#L26) in the [theorem for a fixed section](preview/sections/13/101.lean#L183). |

## 14. A scalar flux comparison

| Equation | Page | Subject | Scope | Lean reference |
| --- | ---: | --- | --- | --- |
| [(14.1)](../exterior-classification.tex#L4575-L4582) | 58 | Frame variables for the two signs | Input | [Frame constraints](preview/proof/integration_tod3/PairedFluxGControl.lean#L22) used to control the common source. |
| [(14.2)](../exterior-classification.tex#L4591-L4597) | 58 | The two quadratic forms | Estimate | [Defect coercivity for each parameter](preview/proof/integration_tod3/PairedFluxDefectCoercion.lean#L22) and [uniform control on the interval](preview/proof/integration_tod3/PairedFluxDefectCoercion.lean#L93). |
| [(14.3)](../exterior-classification.tex#L4613-L4615) | 58 | Common scalar source | Estimate | [Mixed terms](preview/proof/integration_tod3/PairedFluxActualMargin.lean#L30) and [the two bounds for the same source](preview/proof/integration_tod3/PairedFluxGControl.lean#L22). |
| [(14.4)](../exterior-classification.tex#L4779-L4788) | 60 | Scalar energy and flux | Local step | [Local signed comparison](preview/proof/_native_ldh_flux_15/C30RSeatFluxOriginal.lean#L44), [derivative at the switch](preview/proof/integration_tod3/PairedFluxWeakSwitch.lean#L41) and [weak extension across the seam](preview/sections/14/130.lean#L35). |
| [(14.5)](../exterior-classification.tex#L4795-L4801) | 60 | Remainder and gradient bounds | Estimate | [The factor 150](preview/proof/integration_tod3/PairedFluxResidual.lean#L27) and [weighted control of the defect](preview/proof/integration_tod3/PairedFluxActualPhysicalBulkPrices.lean#L33). |
| [(14.6)](../exterior-classification.tex#L4812-L4815) | 60 | Boundary flux at infinity | Application | [Oriented ADM flux](preview/proof/_native_ldh_flux_15/C30RSeatFluxParityGraph.lean#L20) and [decay after integration](preview/proof/_native_ldh_flux_15/C30RSeatFluxActualWholeSphereOutgoingLaw.lean#L19). |

## 15. Approximate Dirac solutions and rigidity

| Equation | Page | Subject | Scope | Lean reference |
| --- | ---: | --- | --- | --- |
| [(15.1)](../exterior-classification.tex#L4840-L4843) | 61 | Spin curvature | Local step | [Curvature contraction](preview/proof/integration_tod3/SpinActualRealPairCurvatureEnergy.lean#L14) and the [normal-frame Lichnerowicz identity](preview/proof/integration_tod3/SpinLichnerowiczJet.lean#L35). |
| [(15.2)](../exterior-classification.tex#L4856-L4862) | 61 | Conformal change of spin connection | Application | [Dirac residual of the conformal seed](preview/proof/integration_tod3/SpinActualMarkedGrowingNativeDiracReceipt.lean#L52) and [local parallel limit](preview/proof/integration_tod3/RecoveryActualSameManifoldDevelopsFromLocalImprovedSpin.lean#L19). |
| [(15.3)](../exterior-classification.tex#L4903-L4910) | 61 | Regularized spinor energy | Identity | [Energy from the regularized current](preview/proof/integration_tod3/SpinActualRealPairCurvatureEnergy.lean#L44) and [the unweighted identity](preview/proof/integration_tod3/SpinActualNativeArbitraryNormCurrent.lean#L93). |
| [(15.4)](../exterior-classification.tex#L4950-L4953) | 62 | Integrated error estimate | Application | [Compactly supported tests](preview/sections/15/163.lean#L32) and [construction of the approximating sequence](preview/sections/15/152.lean#L21). |

## 16. Recovery of the exterior and the Maxwell field

| Equation | Page | Subject | Scope | Lean reference |
| --- | ---: | --- | --- | --- |
| [(16.1)](../exterior-classification.tex#L5107-L5110) | 64 | Asymptotic equality data | Application | [Outer data](preview/sections/13/099.lean#L26) with [the equality conclusion on the same section](preview/sections/15/136.lean#L20). |
| [(16.2)](../exterior-classification.tex#L5122-L5127) | 64 | Global transformed product | Local step | [Primitive identity](preview/proof/integration_tod3/ActualPeriodElimination.lean#L51) and [recovery of time and orbit point](preview/sections/16/314.lean#L46). |
| [(16.3)](../exterior-classification.tex#L5147-L5154) | 64 | Inverse transformation | Application | The [cylinder calculation](preview/sections/16/317.lean#L36) and [static match](preview/proof/MODEL_FOUNDATION_R3.lean#L237) describe the two outcomes. |
| [(16.4)](../exterior-classification.tex#L5162-L5167) | 65 | Reduced scalar equations | Local step | [Gradient and divergence after equality](preview/sections/15/157.lean#L100) and [static lapse differential](preview/sections/16/312.lean#L41). |
| [(16.5)](../exterior-classification.tex#L5172-L5175) | 65 | Harmonic potential | Application | [Gradient representation](preview/sections/15/157.lean#L26) and [the static harmonic equation](preview/sections/16/313.lean#L11). |
| [(16.6)](../exterior-classification.tex#L5192-L5194) | 65 | Conformal Ricci equation | Application | The [flat developing map](preview/proof/integration_tod3/RecoveryActualSameManifoldDevelopsFromLocalImprovedSpin.lean#L74) uses the parallel-spinor conclusion. |
| [(16.7)](../exterior-classification.tex#L5259-L5261) | 66 | Round product | Local step | [Parallel gradient](preview/sections/16/315.lean#L53) and the [round cylinder branch of the development](preview/sections/16/316.lean#L106). |
| [(16.8)](../exterior-classification.tex#L5341-L5343) | 67 | Finite positive pole sum | Estimate | [Inner flux and gradient control](preview/proof/integration_tod3/RecoveryActualMPInnerGradient.lean#L12), [Green representation](preview/proof/integration_tod3/RecoveryActualMPGreenRepresentation.lean#L17) and [physical pole masses](preview/proof/integration_tod3/RecoveryActualTrueFlatPuncturesGiveThePublishedMPCentersAndScalar.lean#L54). |
| [(16.9)](../exterior-classification.tex#L5348-L5354) | 67 | Reconstruction of the multicenter geometry | Model | [Metric](preview/proof/MODEL_FOUNDATION_R3.lean#L107), [electromagnetic field](preview/proof/MODEL_FOUNDATION_R3.lean#L115) and [consequences of matching](preview/proof/TOD2_FORWARD_MP_ACTUAL_ALL_TRUE_ORBIT_ENDS_AND_CENTER_CHARGES_FROM_ANY_MATCHED_H_M16.lean#L23). |
| [(16.10)](../exterior-classification.tex#L5400-L5407) | 67 | Kerr–Newman metric | Model | [Model metric](preview/proof/MODEL_FOUNDATION_R3.lean#L44), [nonpolar coordinate calculation](preview/sections/16/318.lean#L18) and [global match](preview/proof/MODEL_FOUNDATION_R3.lean#L320). |
| [(16.11)](../exterior-classification.tex#L5409-L5416) | 67 | Kerr–Newman field | Model | [Unit electric two-form](preview/proof/MODEL_FOUNDATION_R3.lean#L76), [self-dual field calculation](preview/sections/16/319.lean#L16) and [Cartesian components](preview/proof/TOD2_REALIZATION_KN_ACTUAL_PUBLIC_STAR_EQUALS_NATIVE_MAGNETIC_PENCIL_R3_M5.lean#L19). |

## A. Interior estimates for scalar equations

| Equation | Page | Subject | Scope | Lean reference |
| --- | ---: | --- | --- | --- |
| [(A.1)](../exterior-classification.tex#L5943-L5945) | 74 | Linear equation for difference quotients | Application | [Weak positivity](preview/proof/TOD4_GRAPH_APPENDIX_QUANTITATIVE_WEAK_PHASE_R4.lean#L11) and [local Hölder bounds](preview/proof/TOD4_GRAPH_APPENDIX_ACTUAL_LOCAL_LINEAR_DATA.lean#L28) in the regularity argument. |
