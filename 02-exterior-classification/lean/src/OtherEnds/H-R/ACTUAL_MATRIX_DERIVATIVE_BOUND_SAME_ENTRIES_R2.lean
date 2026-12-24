import TOD2_NORM_ACTUAL_KID_FINITE_NORM_READ
import Mathlib.Analysis.Calculus.FDeriv.Pi
open Set Filter Function
namespace EMClassification
noncomputable section
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Assemble the original ordinary matrix derivative from its actual
component derivatives. With the product supremum norm, no dimension
factor is lost in this packaging. -/
theorem other_end_actual_matrix_derivative_bound_from_same_entries
    {I J : Type*} [Fintype I] [Fintype J]
    (A : X → I → J → ℝ) (x : X) (C : ℝ) (hC : 0 ≤ C)
    (hD : ∀ i j, DifferentiableAt ℝ (fun y => A y i j) x)
    (hB : ∀ i j, ‖fderiv ℝ (fun y => A y i j) x‖ ≤ C) :
    DifferentiableAt ℝ A x ∧ ‖fderiv ℝ A x‖ ≤ C := by
  have hRows (i : I) : DifferentiableAt ℝ (fun y => A y i) x :=
    differentiableAt_pi.mpr (hD i)
  have hA : DifferentiableAt ℝ A x := differentiableAt_pi.mpr hRows
  refine ⟨hA,?_⟩
  apply ContinuousLinearMap.opNorm_le_bound _ hC
  intro v
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg hC (norm_nonneg _))).mpr
  intro i
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg hC (norm_nonneg _))).mpr
  intro j
  let P₁ : (I → J → ℝ) →L[ℝ] (J → ℝ) := ContinuousLinearMap.proj i
  let P₂ : (J → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj j
  let P := P₂.comp P₁
  have hRead := ((P.hasFDerivAt).comp x hA.hasFDerivAt).fderiv
  have hEq : fderiv ℝ (fun y => A y i j) x v = fderiv ℝ A x v i j :=
    congrArg (fun D : X →L[ℝ] ℝ => D v) hRead
  rw [←hEq]
  exact ((fderiv ℝ (fun y => A y i j) x).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right (hB i j) (norm_nonneg _))

end
end EMClassification
#print axioms EMClassification.other_end_actual_matrix_derivative_bound_from_same_entries