import MODEL_FOUNDATION_R3

/-! C30R eq:closed: trace the actual Killing Hessian in the two
differentiated slots. The skew slot cancels against the symmetric
inverse metric without choosing a coordinate where the connection
vanishes. The Ricci identification takes the same curvature tensor. -/
namespace EMClassification.Tod4
open scoped BigOperators
noncomputable section

def inversePairTrace (g : Matrix Ix4 Ix4 ℝ) (A : Ix4 → Ix4 → ℝ) : ℝ :=
  ∑ i : Ix4, ∑ j : Ix4, g i j * A i j

theorem inversePairTrace_skew (g : Matrix Ix4 Ix4 ℝ) (A : Ix4 → Ix4 → ℝ)
    (hG : ∀ i j, g i j = g j i) (hA : ∀ i j, A i j = -A j i) :
    inversePairTrace g A = 0 := by
  unfold inversePairTrace
  have h₁ : (∑ i : Ix4, ∑ j : Ix4, g i j * A i j) =
      ∑ i : Ix4, ∑ j : Ix4, g j i * A j i := Finset.sum_comm
  have h₂ : (∑ i : Ix4, ∑ j : Ix4, g j i * A j i) =
      -(∑ i : Ix4, ∑ j : Ix4, g i j * A i j) := by
    simp only [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [hG j i, hA j i]
    ring
  linarith only [h₁.trans h₂]

theorem killingHessian_trace_eq_neg_curvature (g : Matrix Ix4 Ix4 ℝ)
    (H R : Ix4 → Ix4 → Ix4 → ℝ) (c : Ix4)
    (hG : ∀ i j, g i j = g j i)
    (hk : ∀ a b d, H a b d = -H a d b)
    (hr : ∀ a b d, H a b d - H b a d = R a b d) :
    inversePairTrace g (fun a b => H a b c) =
      -inversePairTrace g (fun a b => R a c b) := by
  have hAbi (a b : Ix4) : H a b c = -(H c a b + R a c b) := by
    rw [hk a b c]
    linarith only [hr a c b]
  calc
    _ = -(inversePairTrace g (fun a b => H c a b) +
          inversePairTrace g (fun a b => R a c b)) := by
      unfold inversePairTrace
      simp only [hAbi, mul_neg, mul_add, Finset.sum_add_distrib, Finset.sum_neg_distrib]
    _ = _ := by rw [inversePairTrace_skew g (fun a b => H c a b) hG (hk c), zero_add]

theorem sameKillingTwoDivergence (g : Matrix Ix4 Ix4 ℝ)
    (H R : Ix4 → Ix4 → Ix4 → ℝ) (c : Ix4) (Ricc : ℝ)
    (hG : ∀ i j, g i j = g j i)
    (hk : ∀ a b d, H a b d = -H a d b)
    (hr : ∀ a b d, H a b d - H b a d = R a b d)
    (hRic : inversePairTrace g (fun a b => R a c b) = Ricc) :
    inversePairTrace g (fun a b => 2 * H a b c) = -2 * Ricc := by
  calc
    _ = 2 * inversePairTrace g (fun a b => H a b c) := by
      unfold inversePairTrace
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = _ := by rw [killingHessian_trace_eq_neg_curvature g H R c hG hk hr, hRic]; ring

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.inversePairTrace_skew
#print axioms EMClassification.Tod4.killingHessian_trace_eq_neg_curvature
#print axioms EMClassification.Tod4.sameKillingTwoDivergence
