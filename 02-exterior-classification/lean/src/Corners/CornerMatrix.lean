import TOD4_GRAPH_ACTUAL_OUTER_SIGNED_PRESSURE_READS_PHYSICAL_FLUX_R3
import TOD4_GRAPH_MODEL_BARRIER_FLUX_R3
import Mathlib.LinearAlgebra.Matrix.Determinant.Misc

open Set Filter Function Matrix
open scoped Topology BigOperators Matrix
namespace EMClassification.Tod4
noncomputable section

/-- Frozen paper (3575): in the ordered chart (t,ρ,y¹,y²) the angular
matrix is arbitrary; no diagonal coordinates or unit angular area are assumed. -/
def c30rRindlerCov (C κ ρ : ℝ) (h : Matrix (Fin 2) (Fin 2) ℝ) : Matrix Ix4 Ix4 ℝ :=
  !![-(C*κ^2*ρ^2),0,0,0; 0,C,0,0; 0,0,h 0 0,h 0 1; 0,0,h 1 0,h 1 1]

theorem c30r_Rindler_determinant_read_of_original_normal_and_screen
    (C κ ρ : ℝ) (h : Matrix (Fin 2) (Fin 2) ℝ) :
    (c30rRindlerCov C κ ρ h).det= -(C^2*κ^2*ρ^2*h.det) := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four, Matrix.det_fin_two]
  simp [c30rRindlerCov,Matrix.det_fin_three,Matrix.submatrix_apply]
  <;> ring

/-- Both needed columns are read by multiplying the genuine nonsingular
inverse of the same covariant 4×4 matrix; no independently specified dual. -/
theorem c30r_Rindler_two_inverse_columns
    (C κ ρ : ℝ) (h : Matrix (Fin 2) (Fin 2) ℝ)
    (c : 0<C) (k : 0<κ) (r : 0<ρ) (hn : 0<h.det) :
    let m := c30rRindlerCov C κ ρ h
    (∀ i : Ix4,m⁻¹ i 0=(if i=0 then -(1/(C*κ^2*ρ^2)) else 0)) ∧
      (∀ i : Ix4,m⁻¹ i 1=(if i=1 then (1/C) else 0)) := by
  intro m
  have d : m.det≠0 := by
    change (c30rRindlerCov C κ ρ h).det≠0
    rw [c30r_Rindler_determinant_read_of_original_normal_and_screen]
    exact neg_ne_zero.mpr (by positivity)
  have eq := Matrix.nonsing_inv_mul m (isUnit_iff_ne_zero.mpr d)
  constructor
  · intro i
    have f := congrArg (fun a : Matrix Ix4 Ix4 ℝ=>a i 0) eq
    change (∑ j : Ix4,m⁻¹ i j*m j 0)=(1:Matrix Ix4 Ix4 ℝ) i 0 at f
    have R : (m⁻¹ i 0)*(-(C*κ^2*ρ^2))=(if i=0 then 1 else 0) := by
      simpa [Fin.sum_univ_four,Matrix.one_apply,m,c30rRindlerCov] using f
    by_cases I : i=0
    · rw [if_pos I] at R ⊢
      field_simp [c.ne',k.ne',r.ne']
      linarith only [R]
    · rw [if_neg I] at R ⊢
      exact (mul_eq_zero.mp R).resolve_right (neg_ne_zero.mpr (by positivity))
  · intro i
    have f := congrArg (fun a : Matrix Ix4 Ix4 ℝ=>a i 1) eq
    change (∑ j : Ix4,m⁻¹ i j*m j 1)=(1:Matrix Ix4 Ix4 ℝ) i 1 at f
    have R : (m⁻¹ i 1)*C=(if i=1 then 1 else 0) := by
      simpa [Fin.sum_univ_four,Matrix.one_apply,m,c30rRindlerCov] using f
    by_cases I : i=1
    · rw [if_pos I] at R ⊢
      exact (eq_div_iff c.ne').mpr R
    · rw [if_neg I] at R ⊢
      exact (mul_eq_zero.mp R).resolve_right c.ne'

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30r_Rindler_two_inverse_columns
