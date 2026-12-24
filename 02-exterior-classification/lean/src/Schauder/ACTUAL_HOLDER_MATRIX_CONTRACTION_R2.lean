import TOD4_SCHAUDER_NEWTON_ACTUAL_COMPENSATED_SPLIT_R6

/-! Multiplication by the true cutoff error matrix in C30R
Appendix L5998. On the same inputs the matrix contraction costs
9 in the supremum and 18 in the Hölder seminorm, with unchanged
support. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Metric
open scoped Topology BigOperators
noncomputable section

def actualNewtonHolderMatrixBound
    (α C : ℝ) (P : SpaceModel→Ix3→Ix3→ℝ) : Prop :=
  (∀ x i j,|P x i j|≤C) ∧
    (∀ x y i j,|P x i j-P y i j|≤C*‖x-y‖^α)

def actualNewtonMatrixContraction
    (B P : SpaceModel→Ix3→Ix3→ℝ) (x : SpaceModel) : ℝ :=
  ∑ i : Ix3,∑ j : Ix3,B x i j*P x i j

theorem actualNewton_matrix_contraction_Holder_prices
    (B P : SpaceModel→Ix3→Ix3→ℝ) (α β K : ℝ)
    (hβ : 0≤β) (_hK : 0≤K)
    (hB : actualNewtonHolderMatrixBound α β B)
    (hP : actualNewtonHolderMatrixBound α K P) :
    (∀ x,|actualNewtonMatrixContraction B P x|≤9*β*K) ∧
    ∀ x y,|actualNewtonMatrixContraction B P x-actualNewtonMatrixContraction B P y|≤
      (18*β*K)*‖x-y‖^α := by
  refine ⟨?_,?_⟩
  · intro x
    unfold actualNewtonMatrixContraction
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _i : Ix3,∑ _j : Ix3,β*K := by
        apply Finset.sum_le_sum
        intro i _
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
        intro j _
        rw [abs_mul]
        exact mul_le_mul (hB.1 x i j) (hP.1 x i j) (abs_nonneg _) hβ
      _ = _ := by simp; ring
  · intro x y
    unfold actualNewtonMatrixContraction
    rw [←Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _i : Ix3,∑ _j : Ix3,((2*β*K)*‖x-y‖^α) := by
        apply Finset.sum_le_sum
        intro i _
        rw [←Finset.sum_sub_distrib]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
        intro j _
        have E : B x i j*P x i j-B y i j*P y i j=
            (B x i j-B y i j)*P x i j+B y i j*(P x i j-P y i j) := by ring
        rw [E]
        have L := mul_le_mul (hB.2 x y i j) (hP.1 x i j) (abs_nonneg _)
          (mul_nonneg hβ (Real.rpow_nonneg (norm_nonneg _) _))
        have R := mul_le_mul (hB.1 y i j) (hP.2 x y i j) (abs_nonneg _) hβ
        have H := (abs_add_le ((B x i j-B y i j)*P x i j) (B y i j*(P x i j-P y i j))).trans
          (by simpa only [abs_mul] using add_le_add L R)
        exact H.trans_eq (by ring)
      _ = _ := by simp; ring

theorem actualNewton_matrix_contraction_keeps_support
    (B P : SpaceModel→Ix3→Ix3→ℝ) (S : Set SpaceModel) (hS : IsClosed S)
    (hB : ∀ x∉S,∀ i j,B x i j=0) :
    tsupport (actualNewtonMatrixContraction B P)⊆S := by
  apply closure_minimal _ hS
  intro x hx
  by_contra h
  apply hx
  unfold actualNewtonMatrixContraction
  simp only [hB x h,zero_mul,Finset.sum_const_zero]

theorem actualNewton_matrix_contraction_sub
    (B P Q : SpaceModel→Ix3→Ix3→ℝ) :
    actualNewtonMatrixContraction B (P-Q)=actualNewtonMatrixContraction B P-actualNewtonMatrixContraction B Q := by
  funext x
  unfold actualNewtonMatrixContraction
  simp only [Pi.sub_apply,mul_sub,Finset.sum_sub_distrib]

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualNewton_matrix_contraction_Holder_prices
#print axioms EMClassification.Tod4.actualNewton_matrix_contraction_keeps_support
#print axioms EMClassification.Tod4.actualNewton_matrix_contraction_sub
