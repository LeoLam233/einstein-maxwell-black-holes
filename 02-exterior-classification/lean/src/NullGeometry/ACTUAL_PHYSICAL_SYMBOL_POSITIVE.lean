import TOD6_HORIZON_HORIZONTAL_SYMBOL_GRADIENT_R2
import TOD6_ACTUAL_HORIZONTAL_COVECTOR_POSITIVE_R4

open Set Function
open scoped BigOperators Manifold
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
namespace ClassificationInput
variable (H : ClassificationInput (M:=M) (S:=S))

theorem actual_horizon_physical_graph_symbol_positive
    (p : M) {O : Set SpaceTimeModel}
    (hO : O ⊆ (extChartAt STModel p).target)
    (z : SpaceTimeModel) (L : SpaceTimeModel ≃L[ℝ] SpaceTimeModel)
    (x : SpaceModel) (t : ℝ) (a : SpaceModel) (ha : a ≠ 0) :
    let q := fluxBoxFrame 1 (by norm_num) (t,x)
    let G := nullFluxBoxMetric (coordTensor H.g p) z L
    z+L q ∈ O →
    chartB (coordTensor H.g p) (z+L q) (L (eAxis 0)) (L (eAxis 0)) < 0 →
    0 < ∑ i : Fin 3, (∑ j : Fin 3, horizonPhysicalGraphA G x i t j * a j)*a i := by
  dsimp only
  intro hq hT
  let q := fluxBoxFrame 1 (by norm_num) (t,x)
  let G := nullFluxBoxMetric (coordTensor H.g p) z L
  have hD : (G q).det < 0 := nullArea_affineMetric_det_negative _ _ _ _
    (actualWritten_lorentz_det_negative H.g H.lorentz p (hO hq))
  have hρ : 0 < chartVolumeDensity G q :=
    Real.sqrt_pos.mpr (abs_pos.mpr hD.ne)
  rw [horizon_actual_horizontal_symbol_gradient_read G x t a (isUnit_iff_ne_zero.mpr hD.ne)]
  exact mul_pos hρ (H.actual_horizon_affine_horizontal_covector_positive p hO z q L hq hT
    (horizonHorizontalCovector a) (horizon_horizontal_covector_ne_zero ha)
    (horizon_horizontal_covector_axis_read a).1)

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.actual_horizon_physical_graph_symbol_positive