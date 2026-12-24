import TOD6_HORIZON_LORENTZ_MATRIX_BOUND_R3
import Mathlib.Analysis.Normed.Operator.Basic

open Set Filter Function
open scoped Topology BigOperators
namespace EMClassification
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Returning physical derivatives have bounded operator norms
whenever their time–time coefficients are bounded, even as the
target frame varies. A fixed source frame supplies its four dual
coordinates; the four target vectors need only be norm bounded. -/
theorem horizon_lorentz_matrix_norm_bound
    (L : E →L[ℝ] E) (A : Fin 4 → Fin 4 → ℝ)
    (q : Fin 4 → E) (p : Fin 4 → E →L[ℝ] ℝ)
    {C D : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hQ : ∀ i, ‖q i‖ ≤ C) (hP : ∀ j, ‖p j‖ ≤ D)
    (hRead : ∀ x, L x = ∑ i, (∑ j, A i j * p j x) • q i)
    (hRow : (∑ i : Fin 3, A 0 i.succ ^ 2) = A 0 0 ^ 2 - 1)
    (hCol : ∀ j : Fin 4, (∑ i : Fin 3, A i.succ j ^ 2) =
        A 0 j ^ 2 + if j = 0 then -1 else 1) :
    ‖L‖ ≤ (16*C*D) * (|A 0 0|+1) := by
  let B := |A 0 0|+1
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hA := horizon_lorentz_matrix_entry_bound A hRow hCol
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro x
  rw [hRead]
  have hOne (i j : Fin 4) : ‖A i j * p j x‖ ≤ B * (D*‖x‖) := by
    rw [norm_mul,Real.norm_eq_abs]
    have hPx := ((p j).le_opNorm x).trans
      (mul_le_mul_of_nonneg_right (hP j) (norm_nonneg _))
    exact mul_le_mul (hA i j) hPx (norm_nonneg _) hB
  have hI (i : Fin 4) : ‖(∑ j, A i j * p j x) • q i‖ ≤ 4*(B*(D*‖x‖))*C := by
    rw [norm_smul]
    have hSum := (norm_sum_le Finset.univ _).trans (Finset.sum_le_sum (fun j _ => hOne i j))
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hSum
    exact mul_le_mul hSum (hQ i) (norm_nonneg _) (by positivity)
  calc
    _ ≤ ∑ i, ‖(∑ j, A i j * p j x) • q i‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin 4, (4*(B*(D*‖x‖))*C) := Finset.sum_le_sum (fun i _ => hI i)
    _ = _ := by rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]; unfold B; push_cast; ring

end
end EMClassification
#print axioms EMClassification.horizon_lorentz_matrix_norm_bound

