import TOD6_HORIZON_WEAK_TEST_NONNEG_LIMIT

open Set Filter Function
open scoped Topology
namespace EMClassification
noncomputable section
variable {X : Type*} [PseudoMetricSpace X]

/-- Bounded Lipschitz factors give an explicit Lipschitz constant for
their product, used for compactly supported rough comparison tests. -/
theorem horizon_bounded_lipschitz_mul
    (f g : X → ℝ) {A B Mf Mg : NNReal}
    (hf : LipschitzWith A f) (hg : LipschitzWith B g)
    (hMf : ∀ x, |f x| ≤ Mf) (hMg : ∀ x, |g x| ≤ Mg) :
    LipschitzWith (Mf*B+Mg*A) (fun x => f x*g x) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [Real.dist_eq]
  have h1 : |g x-g y| ≤ (B:ℝ)*dist x y := by simpa only [Real.dist_eq] using hg.dist_le_mul x y
  have h2 : |f x-f y| ≤ (A:ℝ)*dist x y := by simpa only [Real.dist_eq] using hf.dist_le_mul x y
  have hE : f x*g x-f y*g y = f x*(g x-g y)+g y*(f x-f y) := by ring
  rw [hE]
  calc
    _ ≤ |f x*(g x-g y)|+|g y*(f x-f y)| := abs_add_le _ _
    _ ≤ (Mf:ℝ)*((B:ℝ)*dist x y)+(Mg:ℝ)*((A:ℝ)*dist x y) := by
      rw [abs_mul,abs_mul]
      exact add_le_add (mul_le_mul (hMf x) h1 (abs_nonneg _) Mf.property)
        (mul_le_mul (hMg y) h2 (abs_nonneg _) Mg.property)
    _ = _ := by rw [NNReal.coe_add,NNReal.coe_mul,NNReal.coe_mul]; ring

theorem horizon_lipschitz_reciprocal_shift
    (u : X → ℝ) (τ : NNReal) (hτ : 0 < τ) {C : NNReal}
    (hu : LipschitzWith C u) (hPos : ∀ x, 0 ≤ u x) :
    LipschitzWith (C/τ^2) (fun x => (u x+τ)⁻¹) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [Real.dist_eq]
  have ht : (0:ℝ) < τ := hτ
  have hx : 0 < u x+(τ:ℝ) := add_pos_of_nonneg_of_pos (hPos x) ht
  have hy : 0 < u y+(τ:ℝ) := add_pos_of_nonneg_of_pos (hPos y) ht
  have hId : (u x+(τ:ℝ))⁻¹-(u y+(τ:ℝ))⁻¹ =
      (u y-u x)/((u x+τ)*(u y+τ)) := by
    field_simp
    ring
  rw [hId,abs_div,abs_of_pos (mul_pos hx hy)]
  have hD : (τ:ℝ)^2 ≤ (u x+(τ:ℝ))*(u y+(τ:ℝ)) := by
    rw [pow_two]
    exact mul_le_mul (le_add_of_nonneg_left (hPos x)) (le_add_of_nonneg_left (hPos y)) ht.le hx.le
  calc
    _ ≤ |u y-u x|/((τ:ℝ)^2) :=
      div_le_div_of_nonneg_left (abs_nonneg _) (pow_pos ht _) hD
    _ ≤ ((C:ℝ)*dist x y)/((τ:ℝ)^2) := by
      apply div_le_div_of_nonneg_right _ (sq_nonneg _)
      rw [← Real.dist_eq,dist_comm]
      exact hu.dist_le_mul x y
    _ = _ := by push_cast; ring

end
end EMClassification
#print axioms EMClassification.horizon_bounded_lipschitz_mul
#print axioms EMClassification.horizon_lipschitz_reciprocal_shift
