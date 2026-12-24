import TOD6_HORIZON_GENERATOR_ACTUAL_MIXED_RICCI_R3
import TOD6_ACTUAL_HORIZON_CENTER_STATIONARY_TANGENT_R2
import TOD6_HORIZON_GENERATOR_NULL_TRANSVERSE_PAST
import TOD6_HORIZON_ACTUAL_AFFINE_LORENTZ_FRAME
import TOD6_HORIZON_LIGHT_SCREEN_FROM_WRITTEN_LORENTZ_R3
import DOC_ACTUAL_CHART_CENTER_TENSOR_R3

open Set Metric
open scoped Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
namespace ClassificationInput.ActualHorizonGraphBox
variable {H : ClassificationInput (M:=M) (S:=S)} {p : M} {V : Set M}

theorem actual_horizon_center_stationary_square_nonnegative
    (D : H.ActualHorizonGraphBox p V) (hp : p ∈ H.HplusClosed)
    (hb : DifferentiableAt ℝ (horizonActualGraphDefining D.b) 0)
    (hvert : fderiv ℝ (horizonActualGraphDefining D.b) 0 (eAxis 0) ≠ 0) :
    let G := nullFluxBoxMetric (coordTensor H.g p) (extChartAt STModel p p) D.L
    let k := chartGradient G (horizonActualGraphDefining D.b) 0
    MetricConnectionAt G 0 → IsUnit (G 0).det → chartB G 0 k k = 0 →
    0 ≤ H.g p (H.T p) (H.T p) := by
  dsimp only
  intro hM hU hnull
  let z := extChartAt STModel p p
  let G := nullFluxBoxMetric (coordTensor H.g p) z D.L
  let r := horizonActualGraphDefining D.b
  let k := chartGradient G r 0
  let w : SpaceTimeModel := D.L.symm (H.T p)
  have hw := D.actual_horizon_center_stationary_tangent hp hb
  change fderiv ℝ r 0 (D.L.symm
    (mfderiv STModel 𝓘(ℝ,SpaceTimeModel) (extChartAt STModel p) p (H.T p))) = 0 at hw
  rw [show 𝓘(ℝ,SpaceTimeModel) = STModel from rfl,
    mfderiv_extChartAt_self (I:=STModel) (x:=p)] at hw
  change fderiv ℝ r 0 w = 0 at hw
  have hGrad (v : SpaceTimeModel) : chartB G 0 k v = fderiv ℝ r 0 v :=
    (hM.symm _ _).trans (chartGradient_pair G r 0 v hU)
  have hz := D.written_box 0 (mem_closedBall_self D.radius_pos.le)
  obtain ⟨E,hE⟩ := horizon_actual_affine_written_Lorentz_frame H.g H.lorentz p z 0 D.L hz
  obtain ⟨X,Y,hS⟩ := horizon_lightScreen_from_written_Lorentz_frame (chartB G 0) E hE k
  obtain ⟨N,hN,hX,hY⟩ := hS.transverse hM.symm (show chartB G 0 k (eAxis 0) ≠ 0 by
    rw [hGrad]; exact hvert)
  have hwperp : chartB G 0 k w = 0 := (hGrad w).trans hw
  have hpos := hS.orthogonal_square_nonnegative hM.symm hnull hN hX hY hwperp
  have heq : chartB G 0 w w = H.g p (H.T p) (H.T p) := by
    unfold G
    rw [nullFluxBoxMetric_bilinear,map_zero,add_zero]
    change chartB (coordTensor H.g p) z (D.L (D.L.symm (H.T p))) (D.L (D.L.symm (H.T p))) = _
    have hTread := D.L.apply_symm_apply (show SpaceTimeModel from H.T p)
    rw [hTread]
    rw [horizon_chartB_dotProduct]
    exact chartCenter_tensor_pair H.g p (show SpaceTimeModel from H.T p) (show SpaceTimeModel from H.T p)
  rwa [heq] at hpos

end ClassificationInput.ActualHorizonGraphBox
end
end EMClassification
#print axioms EMClassification.ClassificationInput.ActualHorizonGraphBox.actual_horizon_center_stationary_square_nonnegative