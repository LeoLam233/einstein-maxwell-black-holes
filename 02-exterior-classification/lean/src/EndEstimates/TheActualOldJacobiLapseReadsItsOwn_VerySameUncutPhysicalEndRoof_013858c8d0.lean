import C30RTod5TheActualOldExtremeKillingLapseDecaysWithItsOwnSmallTimeLegAndTheThreeMeasuredFirstHeightColumnsR2
import C30RTod5TheSameActualOldFiniteGraphEventAutomaticallyMakesItsOwnPositiveOrbitReaderSmoothBeforeTransferringTheJacobiTrace
import C30RTod6EachTruePositiveKillingLapseOfTheSamePhysicalConormalHasAllItsSubcriticalSpatialDerivativesWithoutAnInverseLapsePrice
namespace EMClassification.Tod4
open Set Filter Function Matrix ContinuousLinearMap Metric C30RSeatEnds
open Tod3.ChartCovariance Tod3.SpinClifford Tod3.SpinWeak Tod3.RestHarmonic
open scoped Topology ContDiff BigOperators Manifold
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "V" => SpaceModel
local notation "E" => SpaceTimeModel
variable {M S:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace V S]
  [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
  {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}
local notation "Q" => C30RBase H

/-- The unit Jacobi field is evaluated on its original graph, at the very same fixed-alpha event. -/
theorem c30rTod6_the_original_positive_Jacobi_lapse_in_its_own_moving_extreme_graph_has_the_exact_squared_native_pressure_read_of_the_true_Killing_column
    (N:RestActualOriginalPhysicalEndReceipt H τ)(one:N.a=1)
    {u:Q→ℝ}{e:OpenPartialHomeomorph Q V}
    (K:RestMassActualOneGraphNativeADMBook H τ N u e)(tag:K.hasNativeWindows)
    (X:E→M)(q:V→Q)(w:V→ℝ)(T:E→E)(U:Set V)(Uo:IsOpen U)(x:V)(xu:x∈U):
    letI:ChartedSpace V Q:=H.actualOrbitChartedSpace
    letI:IsManifold CutModel ∞ Q:=H.actualOrbitIsManifold
    let σ:=restMassActualOriginalGraphSection H τ N u
    let j:=actualGraphTiltedRepackImmersion w
    let z:=j x
    let G:=restMassActualNativeSpacetimeTensorPull X H.g
    ContMDiff CutModel RModel ∞ u→ContMDiff CutModel STModel ∞ σ→
    ContDiffOn ℝ ∞ w U→ContMDiffAt NativeSpaceTimeModel STModel ∞ X z→
    (∀y∈U,X (j y)=σ (q y))→
    (G z).transpose=G z→IsUnit (G z).det→
    0<actualGraphNativeFullJetPressure G (actualGraphFullJetDisplay w x)→
    mfderiv NativeSpaceTimeModel STModel X z (T z)=H.T (X z)→
    let qJet:=(actualGraphFullJetDisplay w x).2.2
    c30rTod5OwnMatrixConormalPressure (G z,qJet)*(K.N (q x))^2=
      (T z 0-∑i:Ix3,qJet i*T z i.succ)^2:=by
  letI:ChartedSpace V Q:=H.actualOrbitChartedSpace
  letI:IsManifold CutModel ∞ Q:=H.actualOrbitIsManifold
  intro σ j z G us ss ws xs event sym unit pr push qJet
  have qs:=c30rTod5_the_same_literal_positive_old_graph_event_recovers_its_smooth_original_orbit_read_from_its_own_product_inverse
    N u X w q U Uo x xu ws xs event
  have P:=c30rTod5_the_written_old_graph_pressure_is_its_own_native_full_jet_pressure G w x
  have pos:0<stationaryGraphPressure G (actualGraphVerticalPhysicalSlope w) z:=P ▸ pr
  have eq:X∘j=ᶠ[𝓝 x]σ∘q:=(Uo.eventually_mem xu).mono event
  have rd:=c30rTod5_the_written_lapse_of_the_true_finite_old_graph_is_the_absolute_native_jacobi_lapse_of_that_same_old_section
    N one K tag X q w G T x us (qs.mdifferentiableAt (by simp)) (ss.contMDiffAt.mdifferentiableAt (by simp))
    ((ws.contDiffAt (Uo.mem_nhds xu)).differentiableAt (by simp))
    (xs.mdifferentiableAt (by simp)) eq rfl sym unit pos push
  let v:=actualGraphVerticalPhysicalSlope w
  have gx(i j:Ix4):G z i j=G z j i:=(congrArg (fun a:Matrix Ix4 Ix4 ℝ=>a i j) sym).symm
  have pair:=c30rTod6_pairing_the_native_graph_normal_with_any_original_stationary_column_recovers_its_own_full_graph_conormal G v z (T z) gx unit
  have ax:(actualAxisRepack z).2=x:=by
    change (actualAxisRepack (actualAxisRepack.symm (w x,x))).2=x
    rw [actualAxisRepack.apply_symm_apply]
  have vp(i:Ix3):v z i=qJet i:=by
    change horizonWrittenDualVector (fderiv ℝ w (actualAxisRepack z).2) i=qJet i
    rw [ax];rfl
  have eabs:|K.N (q x)|=|(T z 0-∑i:Ix3,v z i*T z i.succ)/Real.sqrt (stationaryGraphPressure G v z)|:=by
    rw [←pair,abs_neg];exact rd
  have square:=congrArg (fun a:ℝ=>a^2) eabs
  have posV : 0<stationaryGraphPressure G v z:=pos
  simp only [sq_abs,div_pow,Real.sq_sqrt posV.le] at square
  have pressure:c30rTod5OwnMatrixConormalPressure (G z,qJet)=stationaryGraphPressure G v z:=P
  rw [pressure,←Finset.sum_congr rfl (fun i _=>congrArg (fun a:ℝ=>a*T z i.succ) (vp i))]
  exact (mul_comm _ _).trans ((eq_div_iff pos.ne').mp square)
end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod6_the_original_positive_Jacobi_lapse_in_its_own_moving_extreme_graph_has_the_exact_squared_native_pressure_read_of_the_true_Killing_column
