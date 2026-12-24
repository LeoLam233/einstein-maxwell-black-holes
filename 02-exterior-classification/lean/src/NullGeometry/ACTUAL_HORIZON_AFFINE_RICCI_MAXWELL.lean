import TOD6_HORIZON_PHYSICAL_AFFINE_NULL_RICCI_R3
import TOD6_HORIZON_ACTUAL_AFFINE_METRIC_CONNECTION_SMOOTH_R2
import TOD6_ACTUAL_HORIZON_MAXWELL_PULLBACK_ZERO_R3
import TOD6_ACTUAL_HORIZON_DUAL_MAXWELL_PULLBACK_ZERO
import GEODESIC_ACTUAL_WRITTEN_NEC

open Set Filter Function Matrix
open scoped Topology ContDiff Manifold BigOperators
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
namespace ClassificationInput
variable (H : ClassificationInput (M:=M) (S:=S))

theorem actual_horizon_affine_connection_and_jet
    (p : M) (z₀ : SpaceTimeModel) (L : SpaceTimeModel ≃L[ℝ] SpaceTimeModel) {x : SpaceTimeModel}
    (hx : z₀+L x ∈ (extChartAt STModel p).target) :
    let G := nullFluxBoxMetric (coordTensor H.g p) z₀ L
    MetricConnectionAt G x ∧ MetricJetAt G x := by
  dsimp only
  let F := fun y : SpaceTimeModel => z₀+L y
  let D := F ⁻¹' (extChartAt STModel p).target
  have hF : Continuous F := continuous_const.add L.continuous
  have hO : IsOpen D := (isOpen_extChartAt_target p).preimage hF
  have hS := nullArea_affineMetric_symm (coordTensor H.g p) z₀ L (coordTensor_symm H.g H.lorentz p)
  have hDet (y : SpaceTimeModel) (hy : y ∈ D) :
      (nullFluxBoxMetric (coordTensor H.g p) z₀ L y).det ≠ 0 :=
    (nullArea_affineMetric_det_negative _ _ _ _
      (actualWritten_lorentz_det_negative H.g H.lorentz p hy)).ne
  exact horizon_written_metricConnectionAt_of_smooth_coefficients _ hO
    (horizon_actual_affineMetric_smooth_on_written_domain H.g H.g_smooth p z₀ L) hDet hS hx

theorem actual_horizon_affine_written_null_Ricci
    (p : M) (z₀ : SpaceTimeModel) (L : SpaceTimeModel ≃L[ℝ] SpaceTimeModel) {x : SpaceTimeModel}
    (hx : z₀+L x ∈ (extChartAt STModel p).target) (k : SpaceTimeModel) :
    let G := coordTensor H.g p
    let G' := nullFluxBoxMetric G z₀ L
    let z := z₀+L x
    (fun i => k i) ⬝ᵥ (Matrix.of (ricci G' x) *ᵥ fun j => k j) =
      (fun i => L k i) ⬝ᵥ (Matrix.of (ricci G z) *ᵥ fun j => L k j) := by
  dsimp only
  let G := coordTensor H.g p
  let G' := nullFluxBoxMetric G z₀ L
  let z := z₀+L x
  have h₀ := actualMetricConnectionAt H.g H.g_smooth H.lorentz p z hx
  have h₁ := H.actual_horizon_affine_connection_and_jet p z₀ L hx
  apply horizon_affine_null_ricci_conjugate G G' z₀ x L h₀.Γ h₁.1.Γ _ k
  have hF : Continuous (fun y : SpaceTimeModel => z₀+L y) := continuous_const.add L.continuous
  filter_upwards [hF.continuousAt.eventually ((isOpen_extChartAt_target p).mem_nhds hx)] with y hy
  intro u v
  exact horizon_affine_metric_connection_slots G z₀ y L
    (coordTensor_symm H.g H.lorentz p) (chartB_symm H.g H.lorentz p _)
    (actualMetricJetAt H.g H.g_smooth p _ hy)
    (actualWritten_lorentz_det_negative H.g H.lorentz p hy)
    (H.actual_horizon_affine_connection_and_jet p z₀ L hy).2 u v

theorem actual_horizon_affine_null_Ricci_nonnegative
    (p : M) (z₀ : SpaceTimeModel) (L : SpaceTimeModel ≃L[ℝ] SpaceTimeModel) {x : SpaceTimeModel}
    (hx : z₀+L x ∈ (extChartAt STModel p).target) (k : SpaceTimeModel) (hK : k ≠ 0) :
    let G' := nullFluxBoxMetric (coordTensor H.g p) z₀ L
    chartB G' x k k = 0 →
    0 ≤ (fun i => k i) ⬝ᵥ (Matrix.of (ricci G' x) *ᵥ fun j => k j) := by
  dsimp only
  intro hNull
  rw [H.actual_horizon_affine_written_null_Ricci p z₀ L hx k]
  apply H.written_null_Ricci_nonnegative p _ hx (L k)
    (fun he => hK (L.injective (he.trans L.map_zero.symm)))
  exact (nullFluxBoxMetric_bilinear _ _ _ _ _ _).symm.trans hNull

theorem actual_horizon_affine_pullback_Maxwell_zero
    (p : M) (z₀ : SpaceTimeModel) (L : SpaceTimeModel ≃L[ℝ] SpaceTimeModel) {x : SpaceTimeModel}
    (hx : z₀+L x ∈ (extChartAt STModel p).target) (k X Y t : SpaceTimeModel) :
    let z := z₀+L x
    let G' := nullFluxBoxMetric (coordTensor H.g p) z₀ L
    LightScreen (chartB G' x) k X Y → chartB G' x k t ≠ 0 →
    chartB G' x k k = 0 →
    (fun i => k i) ⬝ᵥ (Matrix.of (ricci G' x) *ᵥ fun j => k j) = 0 →
    ∀ v, chartB G' x k v = 0 → chartB (coordTensor H.F p) z (L k) (L v) = 0 := by
  dsimp only
  intro hS hT hN hRic v hv
  let G := coordTensor H.g p
  let G' := nullFluxBoxMetric G z₀ L
  let z := z₀+L x
  have hS' : LightScreen (chartB G z) (L k) (L X) (L Y) := by
    constructor <;> rw [← nullFluxBoxMetric_bilinear G z₀ L x]
    exacts [hS.kX,hS.kY,hS.XX,hS.YY,hS.XY]
  have hRic' := (H.actual_horizon_affine_written_null_Ricci p z₀ L hx k).symm.trans hRic
  apply H.actual_horizon_Maxwell_pullback_zero p hx (L k) (L X) (L Y) (L t)
    (isUnit_iff_ne_zero.mpr (actualWritten_lorentz_det_negative H.g H.lorentz p hx).ne)
    hS' (fun he => hT ((nullFluxBoxMetric_bilinear _ _ _ _ _ _).trans he))
    ((nullFluxBoxMetric_bilinear _ _ _ _ _ _).symm.trans hN) hRic' (L v)
  exact (nullFluxBoxMetric_bilinear _ _ _ _ _ _).symm.trans hv

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.actual_horizon_affine_connection_and_jet
#print axioms EMClassification.ClassificationInput.actual_horizon_affine_null_Ricci_nonnegative
#print axioms EMClassification.ClassificationInput.actual_horizon_affine_pullback_Maxwell_zero
