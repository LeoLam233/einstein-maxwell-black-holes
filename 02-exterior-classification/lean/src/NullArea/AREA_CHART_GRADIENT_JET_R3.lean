import NULL_AREA_GRADIENT_READ
import Mathlib.LinearAlgebra.Matrix.Adjugate

open Set Filter Function
open scoped Topology ContDiff BigOperators
namespace EMClassification
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem nullArea_matrix_det_differentiableAt (A : E → Matrix ι ι ℝ) {x : E}
    (hA : ∀ i j, DifferentiableAt ℝ (fun y => A y i j) x) :
    DifferentiableAt ℝ (fun y => (A y).det) x := by
  simp only [Matrix.det_apply,Units.smul_def,zsmul_eq_mul]
  apply DifferentiableAt.fun_sum
  intro σ _
  apply DifferentiableAt.const_mul
  have H (s : Finset ι) : DifferentiableAt ℝ (fun y => ∏ i ∈ s, A y (σ i) i) x := by
    classical
    induction s using Finset.induction_on with
    | empty => simp only [Finset.prod_empty]; exact differentiableAt_const _
    | @insert i s hi ih =>
      simp only [Finset.prod_insert hi]
      exact (hA (σ i) i).mul ih
  exact H Finset.univ

theorem nullArea_chartMetric_inverse_differentiableAt (G : Cov2) {x : SpaceTimeModel}
    (hG : MetricJetAt G x) (hdet : (G x).det ≠ 0) (i j : Ix4) :
    DifferentiableAt ℝ (fun y => (G y)⁻¹ i j) x := by
  have hD : DifferentiableAt ℝ (fun y => ((G y).det)⁻¹) x :=
    (nullArea_matrix_det_differentiableAt G hG).inv hdet
  have hC : DifferentiableAt ℝ (fun y => ((G y).submatrix j.succAbove i.succAbove).det) x :=
    nullArea_matrix_det_differentiableAt _ (fun u v => hG (j.succAbove u) (i.succAbove v))
  simp only [Matrix.inv_def,Ring.inverse_eq_inv,Matrix.smul_apply,smul_eq_mul,
    Matrix.adjugate_fin_succ_eq_det_submatrix]
  exact hD.mul (hC.const_mul _)

/-- The actual inverse-metric gradient is C¹ at a regular metric
point for a C² scalar test. Coordinate components are computed from
that same inverse of the physical metric. -/
theorem nullArea_chartGradient_component_differentiableAt (G : Cov2)
    {x : SpaceTimeModel} {φ : SpaceTimeModel → ℝ}
    (hG : MetricJetAt G x) (hdet : (G x).det ≠ 0) (hφ : ContDiffAt ℝ (1+1) φ x)
    (i : Ix4) :
    DifferentiableAt ℝ (fun y => chartGradient G φ y i) x := by
  change DifferentiableAt ℝ (fun y => ∑ j, (G y)⁻¹ i j * chartPartial φ y j) x
  apply DifferentiableAt.fun_sum
  intro j _
  refine (nullArea_chartMetric_inverse_differentiableAt G hG hdet i j).mul ?_
  exact (hφ.fderiv_right_succ.differentiableAt (by decide)).clm_apply (differentiableAt_const (eAxis j))

theorem nullArea_chartGradient_differentiableAt (G : Cov2)
    {x : SpaceTimeModel} {φ : SpaceTimeModel → ℝ}
    (hG : MetricJetAt G x) (hdet : (G x).det ≠ 0) (hφ : ContDiffAt ℝ (1+1) φ x) :
    DifferentiableAt ℝ (chartGradient G φ) x := by
  have hf : (fun y : SpaceTimeModel => ∑ i : Ix4, chartGradient G φ y i • eAxis i) =
      chartGradient G φ := funext fun y => sum_smul_eAxis (chartGradient G φ y)
  rw [← hf]
  exact DifferentiableAt.fun_sum (fun i _ =>
    (nullArea_chartGradient_component_differentiableAt G hG hdet hφ i).smul (differentiableAt_const _))

end
end EMClassification
#print axioms EMClassification.nullArea_matrix_det_differentiableAt
#print axioms EMClassification.nullArea_chartMetric_inverse_differentiableAt
#print axioms EMClassification.nullArea_chartGradient_component_differentiableAt
#print axioms EMClassification.nullArea_chartGradient_differentiableAt
