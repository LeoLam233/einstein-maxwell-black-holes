import NULL_AREA_PROJECTED_DET_REGULARITY
import NULL_AREA_CHART_GRADIENT_JET_R3

open Set Filter Function
open scoped Topology ContDiff BigOperators
namespace EMClassification
noncomputable section

theorem nullArea_chartMetric_inverse_contDiffAt (G : Cov2) {x : SpaceTimeModel}
    (hG : ∀ i j, ContDiffAt ℝ 1 (fun y => G y i j) x)
    (hdet : (G x).det ≠ 0) (i j : Ix4) :
    ContDiffAt ℝ 1 (fun y => (G y)⁻¹ i j) x := by
  have hD : ContDiffAt ℝ 1 (fun y => ((G y).det)⁻¹) x :=
    (nullArea_matrix_det_contDiffAt G hG).inv hdet
  have hC : ContDiffAt ℝ 1 (fun y => ((G y).submatrix j.succAbove i.succAbove).det) x :=
    nullArea_matrix_det_contDiffAt _ (fun u v => hG (j.succAbove u) (i.succAbove v))
  simp only [Matrix.inv_def,Ring.inverse_eq_inv,Matrix.smul_apply,smul_eq_mul,
    Matrix.adjugate_fin_succ_eq_det_submatrix]
  exact hD.mul (contDiffAt_const.mul hC)

theorem nullArea_chartGradient_contDiffAt (G : Cov2)
    {x : SpaceTimeModel} {φ : SpaceTimeModel → ℝ}
    (hG : ∀ i j, ContDiffAt ℝ 1 (fun y => G y i j) x)
    (hdet : (G x).det ≠ 0) (hφ : ContDiffAt ℝ (1+1) φ x) :
    ContDiffAt ℝ 1 (chartGradient G φ) x := by
  have hh (i : Ix4) : ContDiffAt ℝ 1 (fun y => chartGradient G φ y i) x := by
    change ContDiffAt ℝ 1 (fun y => ∑ j, (G y)⁻¹ i j * chartPartial φ y j) x
    apply ContDiffAt.sum
    intro j _
    exact (nullArea_chartMetric_inverse_contDiffAt G hG hdet i j).mul
      (hφ.fderiv_right_succ.clm_apply contDiffAt_const)
  have hf : (fun y : SpaceTimeModel => ∑ i : Ix4, chartGradient G φ y i • eAxis i) =
      chartGradient G φ := funext fun y => sum_smul_eAxis (chartGradient G φ y)
  rw [← hf]
  exact ContDiffAt.sum (fun i _ => (hh i).smul contDiffAt_const)

end
end EMClassification
#print axioms EMClassification.nullArea_chartMetric_inverse_contDiffAt
#print axioms EMClassification.nullArea_chartGradient_contDiffAt
