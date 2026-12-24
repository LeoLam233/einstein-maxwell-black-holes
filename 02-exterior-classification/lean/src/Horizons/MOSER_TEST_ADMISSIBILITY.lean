import TOD6_HORIZON_ROUGH_TEST_LIPSCHITZ_PRODUCT_R3

open Set Filter Function
open scoped Topology
namespace EMClassification
noncomputable section
variable {X : Type*} [PseudoMetricSpace X]

theorem horizon_bounded_lipschitz_nat_power
    (f : X → ℝ) {C M : NNReal} (hf : LipschitzWith C f) (hM : ∀ x, |f x| ≤ M)
    (n : ℕ) : ∃ D : NNReal, LipschitzWith D (fun x => f x^n) := by
  induction n with
  | zero =>
      refine ⟨0,?_⟩
      simpa only [pow_zero] using (LipschitzWith.const (α:=X) (1:ℝ))
  | succ n ih =>
      obtain ⟨D,hD⟩ := ih
      have hM' (x : X) : |f x^n| ≤ (M^n : NNReal) := by
        rw [abs_pow,NNReal.coe_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (hM x) _
      refine ⟨M^n*C+M*D,?_⟩
      simpa only [pow_succ] using horizon_bounded_lipschitz_mul
        (fun x => f x^n) f hD hf hM' hM

/-- Every actual exponent in the dyadic-three Moser sequence is
natural. The nonnegative cut-off power test is therefore Lipschitz
with exactly the original compact support constraint. -/
theorem horizon_moser_rough_power_test
    (χ W : X → ℝ) {Cχ CW Mχ MW : NNReal}
    (hχ : LipschitzWith Cχ χ) (hW : LipschitzWith CW W)
    (hχb : ∀ x, |χ x| ≤ Mχ) (hWb : ∀ x, |W x| ≤ MW)
    (hWp : ∀ x, 0 ≤ W x) (n : ℕ) :
    let φ := fun x => χ x^2 * W x^n
    (∃ C : NNReal, LipschitzWith C φ) ∧
      (∀ x, 0 ≤ φ x) ∧ tsupport φ ⊆ tsupport χ := by
  dsimp only
  obtain ⟨A,hA⟩ := horizon_bounded_lipschitz_nat_power χ hχ hχb 2
  obtain ⟨B,hB⟩ := horizon_bounded_lipschitz_nat_power W hW hWb n
  have hBχ (x : X) : |χ x^2| ≤ (Mχ^2 : NNReal) := by
    rw [abs_pow,NNReal.coe_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hχb x) _
  have hBW (x : X) : |W x^n| ≤ (MW^n : NNReal) := by
    rw [abs_pow,NNReal.coe_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hWb x) _
  refine ⟨⟨Mχ^2*B+MW^n*A,horizon_bounded_lipschitz_mul _ _ hA hB hBχ hBW⟩,
    fun x => mul_nonneg (sq_nonneg _) (pow_nonneg (hWp x) n),?_⟩
  apply closure_minimal _ isClosed_closure
  intro x hx
  apply subset_tsupport χ
  intro h
  exact hx (by simp [h])

/-- The true logarithmic quotient test at any fixed positive τ is
nonnegative and Lipschitz, with the same cutoff support. -/
theorem horizon_moser_rough_log_test
    (χ u : X → ℝ) (τ : NNReal) (hτ : 0 < τ) {Cχ Cu Mχ : NNReal}
    (hχ : LipschitzWith Cχ χ) (hu : LipschitzWith Cu u)
    (hχb : ∀ x, |χ x| ≤ Mχ) (huPos : ∀ x, 0 ≤ u x) :
    let φ := fun x => χ x^2 * (u x+τ)⁻¹
    (∃ C : NNReal, LipschitzWith C φ) ∧
      (∀ x, 0 ≤ φ x) ∧ tsupport φ ⊆ tsupport χ := by
  dsimp only
  obtain ⟨A,hA⟩ := horizon_bounded_lipschitz_nat_power χ hχ hχb 2
  have hg := horizon_lipschitz_reciprocal_shift u τ hτ hu huPos
  have hχ₂ (x : X) : |χ x^2| ≤ (Mχ^2 : NNReal) := by
    rw [abs_pow,NNReal.coe_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hχb x) _
  have ht : (0:ℝ) < τ := hτ
  have hgB (x : X) : |(u x+τ)⁻¹| ≤ ((τ⁻¹ : NNReal):ℝ) := by
    rw [abs_of_nonneg (inv_nonneg.mpr (add_nonneg (huPos x) ht.le)),NNReal.coe_inv]
    exact (inv_le_inv₀ (by linarith [huPos x]) ht).2 (le_add_of_nonneg_left (huPos x))
  refine ⟨⟨Mχ^2*(Cu/τ^2)+τ⁻¹*A,horizon_bounded_lipschitz_mul _ _ hA hg hχ₂ hgB⟩,
    fun x => mul_nonneg (sq_nonneg _) (inv_nonneg.mpr (add_nonneg (huPos x) ht.le)),?_⟩
  apply closure_minimal _ isClosed_closure
  intro x hx
  apply subset_tsupport χ
  intro h
  exact hx (by simp [h])

end
end EMClassification
#print axioms EMClassification.horizon_bounded_lipschitz_nat_power
#print axioms EMClassification.horizon_moser_rough_power_test
#print axioms EMClassification.horizon_moser_rough_log_test