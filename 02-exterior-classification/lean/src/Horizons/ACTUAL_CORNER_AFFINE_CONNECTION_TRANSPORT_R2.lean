import RAY_ACTUAL_PHASE_JET_R2
import TOD6_ACTUAL_HORIZON_AFFINE_RICCI_MAXWELL

open Set Filter Function
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section

/-- Christoffel cocycle at the actual old horizon center under
a recentering by the very same affine physical graph frame. -/
theorem horizon_corner_connection_in_actual_affine_normalization
    (G F : Cov2) (R : SpaceTimeModel → SpaceTimeModel) (x : SpaceTimeModel)
    (L : SpaceTimeModel ≃L[ℝ] SpaceTimeModel)
    (hConn : ConnectionMap G F R x)
    (z : SpaceTimeModel) (hz : R x = z)
    (hΓ : ∀ u v, L (chartGamma (nullFluxBoxMetric F z L) 0 u v) =
      chartGamma F z (L u) (L v))
    (hJ : ∀ v, L (fderiv ℝ (fun y => L.symm (R y-z)) x v) = fderiv ℝ R x v)
    (hJ₂ : ∀ u v, L (fderiv ℝ (fderiv ℝ (fun y => L.symm (R y-z))) x u v) =
      fderiv ℝ (fderiv ℝ R) x u v) :
    ConnectionMap G (nullFluxBoxMetric F z L) (fun y => L.symm (R y-z)) x := by
  intro u v
  let A := fun y => L.symm (R y-z)
  have hA : A x = 0 := by simp only [A,hz,sub_self,map_zero]
  apply L.injective
  change L (fderiv ℝ (fderiv ℝ A) x u v +
    chartGamma (nullFluxBoxMetric F z L) (A x) (fderiv ℝ A x u) (fderiv ℝ A x v)) =
    L (fderiv ℝ A x (chartGamma G x u v))
  rw [map_add,hA,hJ₂,hΓ,hJ,hJ,hJ,←hz]
  exact hConn u v

/-- The native original centered Hessian and Christoffel slots
already pay the exact GNC normalization source used by the corner. -/
theorem ClassificationInput.actual_horizon_affine_center_has_same_connection_slots
    {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
    [TopologicalSpace S] [ChartedSpace SpaceModel S]
    [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
    [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
    (H : ClassificationInput (M:=M) (S:=S)) (p : M)
    (L : SpaceTimeModel ≃L[ℝ] SpaceTimeModel) (u v : SpaceTimeModel) :
    let F := coordTensor H.g p
    let z := extChartAt STModel p p
    L (chartGamma (nullFluxBoxMetric F z L) 0 u v) = chartGamma F z (L u) (L v) := by
  dsimp only
  let F := coordTensor H.g p
  let z := extChartAt STModel p p
  have hZ : z + L 0 = z := by rw [map_zero,add_zero]
  have hz : z + L 0 ∈ (extChartAt STModel p).target := hZ.symm ▸ mem_extChartAt_target p
  have h := horizon_affine_metric_connection_slots F z 0 L
    (coordTensor_symm H.g H.lorentz p) (chartB_symm H.g H.lorentz p _)
    (actualMetricJetAt H.g H.g_smooth p _ hz)
    (actualWritten_lorentz_det_negative H.g H.lorentz p hz)
    (H.actual_horizon_affine_connection_and_jet p z L hz).2 u v
  rwa [hZ] at h

end
end EMClassification
#print axioms EMClassification.horizon_corner_connection_in_actual_affine_normalization
#print axioms EMClassification.ClassificationInput.actual_horizon_affine_center_has_same_connection_slots
