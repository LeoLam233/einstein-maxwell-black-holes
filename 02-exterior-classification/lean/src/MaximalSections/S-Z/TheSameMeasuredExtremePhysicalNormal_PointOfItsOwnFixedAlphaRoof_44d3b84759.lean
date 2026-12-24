import C30RTod5TheActualOldExtremeKillingLapseDecaysWithItsOwnSmallTimeLegAndTheThreeMeasuredFirstHeightColumnsR2
import C30RTod5TheSameActualOldFiniteGraphEventAutomaticallyMakesItsOwnPositiveOrbitReaderSmoothBeforeTransferringTheJacobiTrace

namespace EMClassification.Tod4
open Set Filter Function Matrix ContinuousLinearMap Metric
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

/-- Quantitative old lapse of the *same* original ADM/Jacobi book
at a point of a real fixed-alpha roof. The smooth orbit reader is
obtained from that event's original physical product inverse, not
from a new coordinate choice or a refoliation. -/
theorem c30rTod5_the_genuine_old_extreme_roof_with_small_first_columns_pays_the_lapse_of_the_same_original_native_Jacobi_graph
    (N:RestActualOriginalPhysicalEndReceipt H τ)(one:N.a=1)
    {u:Q→ℝ}{e:OpenPartialHomeomorph Q V}
    (K:RestMassActualOneGraphNativeADMBook H τ N u e)(tag:K.hasNativeWindows)
    (X:E→M)(q:V→Q)(w:V→ℝ)(T:E→E)(U:Set V)(Uo:IsOpen U)(x:V)(xu:x∈U)
    (ε d m B:ℝ)(ε0:0≤ε)(d0:0≤d)(mp:0<m)(B0:0≤B):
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
    m≤actualGraphNativeFullJetPressure G (actualGraphFullJetDisplay w x)→
    mfderiv NativeSpaceTimeModel STModel X z (T z)=H.T (X z)→
    |T z 0|≤ε→‖T z‖≤B→
    (∀i:Ix3,|fderiv ℝ w x (endUnitAxis i)|≤d)→
    |K.N (q x)|≤(ε+d*(3*B))/Real.sqrt m:=by
  letI:ChartedSpace V Q:=H.actualOrbitChartedSpace
  letI:IsManifold CutModel ∞ Q:=H.actualOrbitIsManifold
  intro σ j z G us ss ws xs event sym unit pr push clock terms slope
  have qs:=c30rTod5_the_same_literal_positive_old_graph_event_recovers_its_smooth_original_orbit_read_from_its_own_product_inverse
    N u X w q U Uo x xu ws xs event
  have P:=c30rTod5_the_written_old_graph_pressure_is_its_own_native_full_jet_pressure G w x
  have pos:0<stationaryGraphPressure G (actualGraphVerticalPhysicalSlope w) z:=mp.trans_le (P ▸ pr)
  have eq:X∘j=ᶠ[𝓝 x]σ∘q:=(Uo.eventually_mem xu).mono event
  have rd:=c30rTod5_the_written_lapse_of_the_true_finite_old_graph_is_the_absolute_native_jacobi_lapse_of_that_same_old_section
    N one K tag X q w G T x us (qs.mdifferentiableAt (by simp)) (ss.contMDiffAt.mdifferentiableAt (by simp))
    ((ws.contDiffAt (Uo.mem_nhds xu)).differentiableAt (by simp))
    (xs.mdifferentiableAt (by simp)) eq rfl sym unit pos push
  exact c30rTod5_the_same_actual_extreme_lapse_is_bounded_by_its_written_small_time_column_and_all_three_true_height_columns
    G w x (T z) (K.N (q x)) ε d m B ε0 d0 mp B0 sym unit pr clock terms slope rd

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_genuine_old_extreme_roof_with_small_first_columns_pays_the_lapse_of_the_same_original_native_Jacobi_graph
