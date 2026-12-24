import DOC_ACTUAL_AF_FIRST_RADIUS
import Mathlib.Analysis.Calculus.Deriv.Mul

open Set Filter
open scoped Topology
namespace EMClassification
noncomputable section

def endMatrixPair (A : Matrix Ix3 Ix3 ℝ) (v w : SpaceModel) : ℝ :=
  ∑ i, ∑ j, A i j * v i * w j

def endMatrixDiff (h : SpatialCov2) (x d : SpaceModel) : Matrix Ix3 Ix3 ℝ :=
  fun i j => fderiv ℝ (fun y => h y i j) x d

theorem endMatrixPair_bound {A : Matrix Ix3 Ix3 ℝ} {δ : ℝ} (ha : ∀ i j, |A i j| ≤ δ)
    (v w : SpaceModel) : |endMatrixPair A v w| ≤ 9 * δ * ‖v‖ * ‖w‖ := by
  have hh (u : SpaceModel) (i : Ix3) : |u i| ≤ ‖u‖ := by
    simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le u i
  have hδ := (abs_nonneg _).trans (ha 0 0)
  calc
    _ ≤ ∑ i : Ix3, ∑ j : Ix3, |A i j * v i * w j| := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      exact Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Ix3, ∑ _j : Ix3, δ * ‖v‖ * ‖w‖ := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      rw [abs_mul,abs_mul]
      exact mul_le_mul (mul_le_mul (ha i j) (hh v i) (abs_nonneg _) hδ)
        (hh w j) (abs_nonneg _) (by positivity)
    _ = _ := by simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero];ring

theorem endMatrixDiff_bound {h : SpatialCov2} {x : SpaceModel} {δ : ℝ}
    (ha : ∀ i j, ‖fderiv ℝ (fun y => h y i j) x‖ ≤ δ) (d v w : SpaceModel) :
    |endMatrixPair (endMatrixDiff h x d) v w| ≤ 9 * (δ * ‖d‖) * ‖v‖ * ‖w‖ := by
  apply endMatrixPair_bound
  intro i j
  let D := fderiv ℝ (fun y => h y i j) x
  change |D d| ≤ _
  rw [← Real.norm_eq_abs]
  exact (D.le_opNorm d).trans (mul_le_mul_of_nonneg_right (ha i j) (norm_nonneg _))

theorem endMatrixPair_deriv {h : SpatialCov2} {x : SpaceModel}
    (ha : ∀ i j, DifferentiableAt ℝ (fun y => h y i j) x) (d v w : SpaceModel) :
    fderiv ℝ (fun y => endMatrixPair (h y) v w) x d =
      endMatrixPair (endMatrixDiff h x d) v w := by
  let r := fun t : ℝ => x + t • d
  have h0 : x = r 0 := by simp [r]
  have hr : HasDerivAt r d 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const d).const_add x
  have hf : DifferentiableAt ℝ (fun y => endMatrixPair (h y) v w) x := by
    apply DifferentiableAt.fun_sum
    intro i _
    apply DifferentiableAt.fun_sum
    intro j _
    exact ((ha i j).mul_const _).mul_const _
  apply (hf.hasFDerivAt.comp_hasDerivAt_of_eq 0 hr h0).unique
  simp only [endMatrixPair,endMatrixDiff]
  apply HasDerivAt.fun_sum
  intro i _
  apply HasDerivAt.fun_sum
  intro j _
  exact (((ha i j).hasFDerivAt.comp_hasDerivAt_of_eq 0 hr h0).mul_const _).mul_const _

end
end EMClassification
#print axioms EMClassification.endMatrixPair_bound
#print axioms EMClassification.endMatrixDiff_bound
#print axioms EMClassification.endMatrixPair_deriv
