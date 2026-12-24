import C30RTod5TheSameRegularFiniteGraphNormalPairsWithEveryActualOriginalOldSectionTangentWithoutChangingTheOldPhysicalGraph
import C30RTod5TheGenuinePhysicalWriterHasItsFullNativeRankFromItsOwnNondegeneratePullbackOfTheOriginalLorentzMetricR2
import C30RTod5TheActualPositiveGraphPressureSuppliesItsExactUnitNormalFutureRowAndAllThreeTangentOrthogonalities
import C30RSeatSpin.OriginalPhysicalTheSameMeasuredOldJacobiLapseIsTheAbsolutePhysicalKillingPairingOfAnyUnitNormalToThatVeryOldSectionR3

namespace EMClassification.Tod4
open Set Filter Function Matrix ContinuousLinearMap
open Tod3.ChartCovariance Tod3.SpinClifford Tod3.SpinWeak Tod3.RestHarmonic
open scoped Manifold Topology ContDiff
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "V" => SpaceModel
local notation "E" => SpaceTimeModel
variable {M S:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace V S]
  [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
  {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}
local notation "Q" => C30RBase H

/-- The small lapse in the signed material room is the very same
old Jacobi lapse at the actual orbit point. Neither the physical
normal nor the original orthogonal section is changed. -/
theorem c30rTod5_the_written_lapse_of_the_true_finite_old_graph_is_the_absolute_native_jacobi_lapse_of_that_same_old_section
    (D:RestActualOriginalPhysicalEndReceipt H τ)(one:D.a=1)
    {u:Q→ℝ}{e:OpenPartialHomeomorph Q V}
    (K:RestMassActualOneGraphNativeADMBook H τ D u e)(tag:K.hasNativeWindows)
    (X:E→M)(q:V→Q)(w:V→ℝ)(B:Cov2)(T:E→E)(x:V):
    letI : ChartedSpace V Q := H.actualOrbitChartedSpace
    let σ:=restMassActualOriginalGraphSection H τ D u
    let j:=actualGraphTiltedRepackImmersion w
    let z:=j x
    let L:=mfderiv NativeSpaceTimeModel STModel X z
    let p:=actualGraphVerticalPhysicalSlope w
    let n:=stationaryGraphNormalCoord B p z
    ContMDiff CutModel RModel ∞ u→
    MDifferentiableAt CutModel CutModel q x→MDifferentiableAt CutModel STModel σ (q x)→
    DifferentiableAt ℝ w x→MDifferentiableAt NativeSpaceTimeModel STModel X z→
    X∘j=ᶠ[𝓝 x]σ∘q→
    B z=restMassActualNativeSpacetimeTensorPull X H.g z→
    (B z).transpose=B z→IsUnit (B z).det→0<stationaryGraphPressure B p z→
    L (T z)=H.T (X z)→
    |K.N (q x)|=|chartB B z n (T z)|:=by
  letI : ChartedSpace V Q := H.actualOrbitChartedSpace
  letI : IsManifold CutModel ∞ Q := H.actualOrbitIsManifold
  intro σ j z L p n us qs ss ws xs eq raw sy det pr tr
  obtain ⟨uₙ,_,oₙ⟩:=
    c30rTod5_the_exact_written_normal_of_every_actual_positive_graph_pressure_is_unit_future_and_orthogonal_to_the_same_graph
      B w x ws sy det pr
  have dt : IsUnit (restMassActualNativeSpacetimeTensorPull X H.g z).det:=by
    rw [←raw]
    exact det
  have inj:Function.Injective L:=(c30rTod5_the_same_actual_physical_spacetime_writer_has_full_native_rank_from_its_own_nondegenerate_lorentz_pull H.g X z dt).1
  obtain ⟨a,b⟩:=
    c30rTod5_the_true_regular_finite_graphs_unit_normal_is_a_unit_normal_to_all_tangents_of_the_same_uncut_original_section
      H.g X σ q w x B n ws qs ss xs inj eq raw uₙ oₙ
  let ν:=L n
  have xeq:X z=σ (q x):=eq.self_of_nhds
  have l:=Tod3.RestHarmonic.the_measured_old_Jacobi_lapse_is_the_absolute_original_Killing_pairing_of_every_true_unit_normal_on_its_one_section
    D K tag (q x) us ν a b
  rw [one,inv_one,one_smul] at l
  have B₀:chartB B z n (T z)=H.g (σ (q x)) ν (H.T (σ (q x))):=by
    calc
      _=chartB (restMassActualNativeSpacetimeTensorPull X H.g) z n (T z):=by
        simp only [chartB_eval,raw]
      _=H.g (X z) (L n) (L (T z)):=
        c30rTod5_the_native_four_tensor_of_the_actual_physical_writer_pairs_every_original_tangent X H.g z n (T z)
      _=_:=by rw [tr,xeq];rfl
  exact l.trans (congrArg abs B₀).symm

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_written_lapse_of_the_true_finite_old_graph_is_the_absolute_native_jacobi_lapse_of_that_same_old_section
