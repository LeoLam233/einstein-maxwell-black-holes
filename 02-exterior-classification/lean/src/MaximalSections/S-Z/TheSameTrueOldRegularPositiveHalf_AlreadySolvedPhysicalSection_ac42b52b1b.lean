import C30RTod5OneActualMovingEndWriterOfTheSameUncutOldSectionInheritsItsOwnMaximalEquationAndFutureNormalInAnyPositiveMetricUnitsR2
import C30RTod6TheActualFutureNormalOfTheSmoothTiltedFiniteGraphTransfersItsOwnZeroMaximalGaugeIntoTheNonstationarySpacetimeDivergenceWithoutAnExtraExtension
import C30RTod6TheGenuineClassicalNonstationaryGraphPaysTheWholeWeakTestWithItsPhysicalLowerTermOnItsOwnPositivePressureRoom

namespace EMClassification.Tod4
open Set Filter Function TopologicalSpace MeasureTheory ContinuousLinearMap C30RSeatEnds
open Tod3.ChartCovariance Tod3.SpinClifford Tod3.SpinWeak Tod3.RestHarmonic Tod3.Recovery
open scoped Topology Manifold ContDiff BigOperators
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "V" => SpaceModel
local notation "E" => SpaceTimeModel
variable {M S:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace V S]
  [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
  {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}
local notation "Q" => C30RBase H

/-- The same true positive half of the uncut old maximal graph, in its
physical regular ambient room, pays the whole nonstationary weak
equation. The pressure, unit normal and zero gauge come from its
one original physical event, not from a new local solution. -/
theorem c30rTod5_the_same_old_uncut_maximal_section_satisfies_the_true_half_weak_equation_in_its_registered_regular_writer
    (N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
    (u:Q→ℝ)(X:E→H.actualOutsideOpen)(G:Cov2)(h:V→ℝ)
    (U:Opens V)(W:Opens E):
    letI:=H.actualOrbitChartedSpace
    letI:=H.actualOrbitIsManifold
    let j:=actualGraphTiltedRepackImmersion h
    let p:=actualGraphVerticalPhysicalSlope h
    let n:=fun x=>stationaryGraphNormalCoord G p (j x)
    ContMDiff CutModel RModel ∞ u→
    (∀q:Q,c30rTod5CofinalNativeMaximalAt N Qe 1 q (c30rNativeHeight H u q))→
    ContMDiffOn NativeSpaceTimeModel STModel ∞ X W→
    ContDiffOn ℝ ∞ h U→MapsTo j U W→
    (∀x∈U,∃q:Q,X (j x)=N.product (u q,q))→
    EqOn G (restMassActualNativeSpacetimeTensorPull (fun w=>(X w).val) H.g) W→
    (∀i k,ContDiffOn ℝ ∞ (fun z=>G z i k) W)→
    (∀z∈W,(G z).det<0)→(∀z∈W,(G z).transpose=G z)→
    (∀z∈W,∃L:E≃L[ℝ]E,∀a b,chartB G z a b=graphMinkowskiPair (L a) (L b))→
    (∀x∈U,∀a:E,chartB G (j x) a a<0→∀v:E,chartB G (j x) a v=0→v≠0→0<chartB G (j x) v v)→
    (∀x∈U,chartB G (j x) (eAxis 0) (eAxis 0)<0)→
    ContDiffOn ℝ ∞ n U ∧
    (∀x∈U,0<stationaryGraphPressure G p (j x) ∧ chartB G (j x) (n x) (n x)= -1 ∧
      (∀w,chartB G (j x) (n x) (fderiv ℝ j x w)=0) ∧
      actualGraphImmersionMaximalGauge G j n x=0) ∧
    (∀φ:V→ℝ,ContDiff ℝ ∞ φ→HasCompactSupport φ→tsupport φ⊆U→
      (∫ x,stationaryGraphWeakIntegrand
        (fun y i=>actualGraphVerticalFrozenJetFlux G i.succ (actualGraphFullJetDisplay h y))
        (actualGraphVerticalOriginalLowerSource G∘actualGraphFullJetDisplay h) φ x)=0):=by
  letI:=H.actualOrbitChartedSpace
  letI:=H.actualOrbitIsManifold
  intro j p n us old real hs toW same raw Gs Gd Gy Lor pos tim
  have raw₁:EqOn G (fun z=>((1:ℝ)^2) • restMassActualNativeSpacetimeTensorPull (fun w=>(X w).val) H.g z) W:=by
    simpa only [one_pow,one_smul] using raw
  obtain ⟨ns,paid⟩:=c30rTod5_the_true_original_event_of_the_same_uncut_old_maximal_section_pays_its_own_smooth_normal_and_zero_gauge_in_any_actual_moving_writer
    N Qe u X G h 1 one_pos U W U.isOpen W.isOpen us old real hs toW same raw₁ Gs
      (fun z hz=>(Gd z hz).ne) Gy pos tim
  have hs₂:ContDiffOn ℝ 2 h U:=hs.of_le (by simp)
  have D:∀x∈U,chartVectorDivergence G (stationaryGraphNormalCoord G p) (j x)=0:=
    c30rTod6_the_same_original_finite_graph_normal_and_geometric_zero_gauge_pay_the_spacetime_divergence_of_its_own_explicit_extension_on_the_entire_positive_half
      G h U W Gs Gd Gy Lor hs₂ toW (fun x hx=>(paid x hx).1)
      (fun x hx=>(paid x hx).2.2.1) (fun x hx=>(paid x hx).2.2.2.1)
  have law:=c30rTod6_the_same_original_normal_with_zero_spacetime_divergence_gives_the_full_nonstationary_graph_equation_and_the_compact_weak_test_in_its_own_chart
    G h U W Gs Gd Gy hs₂ toW (fun x hx=>(paid x hx).1) D
  exact ⟨ns,fun x hx=>⟨(paid x hx).1,(paid x hx).2.1,(paid x hx).2.2.1,(paid x hx).2.2.2.1⟩,law.2⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_same_old_uncut_maximal_section_satisfies_the_true_half_weak_equation_in_its_registered_regular_writer
