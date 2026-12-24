import TOD4_SCHAUDER_ACTUAL_NEWTON_HOLDER_OPERATOR
import TOD4_SCHAUDER_ACTUAL_HOLDER_MATRIX_FIXED_POINT

/-! A fixed compact cutoff preserves the actual small Cα
price of the normalized leading coefficient and the
actual Cα source. No regular extension of the background
coefficients is assumed outside the physical box. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Metric
open scoped Topology BigOperators ContDiff
noncomputable section

theorem actualGraph_cutoff_Holder_local_to_global
    (U : Set SpaceModel) (χ u : SpaceModel→ℝ) (α B L M C : ℝ)
    (hB : 0≤B) (hL : 0≤L) (hM : 0≤M) (hC : 0≤C)
    (s : ∀ x∉U,χ x=0)
    (χB : ∀ x,|χ x|≤B) (χH : ∀ x y,|χ x-χ y|≤L*‖x-y‖^α)
    (uB : ∀ x∈U,|u x|≤M) (uH : ∀ x∈U,∀ y∈U,|u x-u y|≤C*‖x-y‖^α) :
    actualNewtonScalarHolderBound α (B*M+B*C+L*M) (fun x=>χ x*u x) := by
  have m : 0≤B*M+B*C+L*M := by positivity
  have c : 0≤B*C+L*M := by positivity
  constructor
  · intro x
    by_cases hx : x∈U
    · rw [abs_mul]
      exact (mul_le_mul (χB x) (uB x hx) (abs_nonneg _) hB).trans (by linarith only [c])
    · change |χ x*u x|≤_
      rw [s x hx,zero_mul,abs_zero]
      exact m
  · intro x y
    have p : 0≤‖x-y‖^α := Real.rpow_nonneg (norm_nonneg _) _
    have d : (B*C+L*M)*‖x-y‖^α≤(B*M+B*C+L*M)*‖x-y‖^α := by
      apply mul_le_mul_of_nonneg_right _ p
      linarith only [mul_nonneg hB hM]
    have W (a b : SpaceModel) (ha : a∈U) (hb : b∉U) :
        |χ a*u a-χ b*u b|≤(B*C+L*M)*‖a-b‖^α := by
      have e := s b hb
      have H := χH a b
      rw [e,sub_zero] at H
      rw [e,zero_mul,sub_zero,abs_mul]
      refine (mul_le_mul H (uB a ha) (abs_nonneg _) (mul_nonneg hL (Real.rpow_nonneg (norm_nonneg _) _))).trans ?_
      rw [mul_right_comm]
      apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (norm_nonneg _) _)
      linarith only [mul_nonneg hB hC]
    by_cases hx : x∈U
    · by_cases hy : y∈U
      · calc
          |χ x*u x-χ y*u y| =
            |χ x*(u x-u y)+(χ x-χ y)*u y| := by congr 1; ring
          _ ≤ |χ x*(u x-u y)|+|(χ x-χ y)*u y| := abs_add_le _ _
          _ ≤ (B*C+L*M)*‖x-y‖^α := by
            rw [abs_mul,abs_mul]
            have L₀ := mul_le_mul (χB x) (uH x hx y hy) (abs_nonneg _) hB
            have L₁ := mul_le_mul (χH x y) (uB y hy) (abs_nonneg _) (mul_nonneg hL p)
            exact (add_le_add L₀ L₁).trans_eq (by ring)
          _ ≤ _ := d
      · exact (W x y hx hy).trans d
    · by_cases hy : y∈U
      · rw [abs_sub_comm]
        exact (W y x hy hx).trans (by rwa [norm_sub_rev y x])
      · change |χ x*u x-χ y*u y|≤_
        rw [s x hx,s y hy,zero_mul,zero_mul,sub_self,abs_zero]
        exact mul_nonneg m p

theorem actualGraph_cutoff_Holder_matrix_local_to_global
    (U : Set SpaceModel) (χ : SpaceModel→ℝ) (A : ActualNewtonMatrixField)
    (α B L M C : ℝ) (hB : 0≤B) (hL : 0≤L) (hM : 0≤M) (hC : 0≤C)
    (s : ∀ x∉U,χ x=0)
    (χB : ∀ x,|χ x|≤B) (χH : ∀ x y,|χ x-χ y|≤L*‖x-y‖^α)
    (uB : ∀ x∈U,∀ i j,|A x i j|≤M)
    (uH : ∀ x∈U,∀ y∈U,∀ i j,|A x i j-A y i j|≤C*‖x-y‖^α) :
    actualNewtonHolderMatrixBound α (B*M+B*C+L*M) (fun x i j=>χ x*A x i j) := by
  have E (i j : Ix3) := actualGraph_cutoff_Holder_local_to_global U χ (fun x=>A x i j) α B L M C
    hB hL hM hC s χB χH (fun x hx=>uB x hx i j) (fun x hx y hy=>uH x hx y hy i j)
  exact ⟨fun x i j=>(E i j).1 x,fun x y i j=>(E i j).2 x y⟩

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGraph_cutoff_Holder_local_to_global
#print axioms EMClassification.Tod4.actualGraph_cutoff_Holder_matrix_local_to_global
