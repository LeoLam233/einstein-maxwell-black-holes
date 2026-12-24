import TOD6_ACTUAL_HORIZON_UPPER_SURFACE_ZERO_SECOND_R4
import TOD6_ACTUAL_RECURRENT_HORIZON_PARAMETRIZED_UPPER_GRAPH
import TOD6_AFFINE_METRIC_SMOOTH
import TOD6_AFFINE_WRITTEN_ISOMETRY

open Set Function
open scoped ContDiff Manifold
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
namespace ClassificationInput
variable (H : ClassificationInput (M:=M) (S:=S))

theorem actual_horizon_upper_parameter_affine_metric_jet
    (p : M) {O : Set SpaceTimeModel} {z : SpaceTimeModel}
    (A : ActualChartIVP (coordTensor H.g p) O z)
    (hO : O ⊆ (extChartAt STModel p).target)
    (L : SpaceTimeModel ≃L[ℝ] SpaceTimeModel)
    (P : SpaceModel →L[ℝ] SpaceTimeModel)
    (x : SpaceModel) (hx : (z,P x) ∈ A.domain) :
    let W := fun y => L.symm (A.exp (z,P y)-z)
    let G := nullFluxBoxMetric (coordTensor H.g p) z L
    ContDiffAt ℝ (1+1) W x ∧ (G (W x)).det < 0 ∧
      (∀ i j, ContDiffAt ℝ 1 (fun y => G y i j) (W x)) ∧
      ∀ u v, chartB G (W x) u v = chartB G (W x) v u := by
  dsimp only
  let W := fun y => L.symm (A.exp (z,P y)-z)
  let G := nullFluxBoxMetric (coordTensor H.g p) z L
  have hExp : A.exp (z,P x) ∈ O := horizon_true_exp_parameter_in_region A hx
  have hBack : z+L (W x) = A.exp (z,P x) := by
    change z+L (L.symm (A.exp (z,P x)-z)) = _
    rw [L.apply_symm_apply]
    abel
  have hZ : z+L (W x) ∈ (extChartAt STModel p).target := by rw [hBack]; exact hO hExp
  refine ⟨L.symm.contDiff.contDiffAt.comp x ((horizon_true_exp_parameter_c2 A P hx).sub
    contDiffAt_const), ?_, nullArea_actual_affineMetric_contDiffAt H.g H.g_smooth p z (W x) L hZ, ?_⟩
  · exact nullArea_affineMetric_det_negative _ _ _ L (actualWritten_lorentz_det_negative H.g H.lorentz p hZ)
  · intro u v
    simp only [nullFluxBoxMetric_bilinear]
    exact chartB_symm H.g H.lorentz p (z+L (W x)) (L u) (L v)

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.actual_horizon_upper_parameter_affine_metric_jet