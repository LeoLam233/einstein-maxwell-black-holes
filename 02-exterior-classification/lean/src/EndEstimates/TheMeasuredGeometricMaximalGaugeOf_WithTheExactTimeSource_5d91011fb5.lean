import C30RTod6TheGenuineClassicalNonstationaryGraphPaysTheWholeWeakTestWithItsPhysicalLowerTermOnItsOwnPositivePressureRoom
import C30RTod6TheActualFutureNormalOfTheSmoothTiltedFiniteGraphTransfersItsOwnZeroMaximalGaugeIntoTheNonstationarySpacetimeDivergenceWithoutAnExtraExtension

namespace EMClassification.C30RSeatEnds
open Set Filter Function MeasureTheory Metric Matrix TopologicalSpace Tod4 Tod3.ChartCovariance Tod3.SpinWeak Tod3.SpinClifford Tod3.RestHarmonic
open scoped Topology BigOperators ContDiff
noncomputable section
set_option autoImplicit false
local notation "V" => SpaceModel
local notation "E" => SpaceTimeModel

/-- On a true bounded positive annulus the geometric conclusion for the same
maximal immersion supplies all compactly supported tests requested by quantitative
compactness, including its nonstationary zero-order time source. -/
theorem c30rTod6_a_genuinely_maximal_positive_finite_end_graph_pays_every_test_supported_on_its_actual_bounded_annulus_with_the_same_spacetime_source
 (G:Cov2)(h:V→ℝ)(z:V)(r:ℝ)(W:Opens E)
 (gS:∀i k,ContDiffOn ℝ ∞ (fun q=>G q i k) W)
 (gN:∀q∈W,(G q).det<0)(sym:∀q∈W,(G q).transpose=G q)
 (lor:∀q∈W,∃L:E≃L[ℝ]E,∀a b,chartB G q a b=graphMinkowskiPair (L a) (L b))
 (hs:ContDiffOn ℝ 2 h (ball z r)):
 let j:=actualGraphTiltedRepackImmersion h
 let p:=actualGraphVerticalPhysicalSlope h
 let n:=fun x=>stationaryGraphNormalCoord G p (j x)
 MapsTo j (ball z r) W→
 (∀x∈ball z r,0<stationaryGraphPressure G p (j x) ∧
  (∀v,chartB G (j x) (n x) (fderiv ℝ j x v)=0) ∧ actualGraphImmersionMaximalGauge G j n x=0)→
 ∀φ:V→ℝ,ContDiff ℝ ∞ φ→tsupport φ⊆ball z r→
 (∫y,stationaryGraphWeakIntegrand
 (fun y i=>actualGraphVerticalFrozenJetFlux G i.succ (actualGraphFullJetDisplay h y))
 (fun y=>actualGraphVerticalOriginalLowerSource G (actualGraphFullJetDisplay h y)) φ y)=0:=by
 intro j p n jw real φ cf sf
 let O:Opens V:=⟨ball z r,isOpen_ball⟩
 have pos:∀x∈O,0<stationaryGraphPressure G p (j x):=fun x hx=>(real x hx).1
 have div:=c30rTod6_the_same_original_finite_graph_normal_and_geometric_zero_gauge_pay_the_spacetime_divergence_of_its_own_explicit_extension_on_the_entire_positive_half
   G h O W gS gN sym lor hs jw pos (fun x hx=>(real x hx).2.1) (fun x hx=>(real x hx).2.2)
 have law:=c30rTod6_the_same_original_normal_with_zero_spacetime_divergence_gives_the_full_nonstationary_graph_equation_and_the_compact_weak_test_in_its_own_chart G h O W gS gN sym hs jw pos div
 have compact:HasCompactSupport φ:=(isCompact_closedBall z r).of_isClosed_subset (isClosed_tsupport _) (sf.trans ball_subset_closedBall)
 exact law.2 φ cf compact sf

end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.c30rTod6_a_genuinely_maximal_positive_finite_end_graph_pays_every_test_supported_on_its_actual_bounded_annulus_with_the_same_spacetime_source
