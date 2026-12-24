import TOD6_OTHER_END_ACTUAL_TRANSVERSE_CUT_DEFINING_FUNCTION_R7
open Set Filter Function
open scoped Topology ContDiff
namespace EMClassification
noncomputable section
variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- On the same genuine spacelike written sweep, a nonzero actual
null tangent is transverse. The local height is normalized by that
very null vector, so an aligned outgoing null tangent reads a
strictly positive time jet without a new sign convention. -/
theorem other_end_actual_spacelike_sweep_height_normalized_by_same_null
    (c : E → V) (x : E) (hc : ContDiffAt ℝ ∞ c x)
    (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (hSp : ∀ y ≠ 0, 0 < B (fderiv ℝ c x y) (fderiv ℝ c x y))
    (k k' : V) (hk : k ≠ 0) (hkN : B k k = 0)
    (r : ℝ) (_hr : 0 < r) (hk' : k' = r • k)
    (hDim : Module.finrank ℝ (E × ℝ) = Module.finrank ℝ V) :
    ∃ ρ : V → ℝ, ρ (c x) = 0 ∧ ContDiffAt ℝ ∞ ρ (c x) ∧
      fderiv ℝ ρ (c x) k = 1 ∧ fderiv ℝ ρ (c x) k' = r ∧
      (∀ᶠ y in 𝓝 x, ρ (c y) = 0) ∧
      ∀ O ∈ 𝓝 x, ∀ᶠ p in 𝓝 (c x), ρ p = 0 → p ∈ c '' O := by
  have hi : Injective (fderiv ℝ c x) := by
    intro a b h
    by_contra hn
    have hp := hSp (a-b) (sub_ne_zero.mpr hn)
    rw [map_sub,h,sub_self,map_zero] at hp
    exact (lt_irrefl 0) hp
  have hT (y : E) (h : fderiv ℝ c x y = k) : False := by
    have hy : y ≠ 0 := fun hy => hk (by simpa [hy] using h.symm)
    have hp := hSp y hy
    rw [h,hkN] at hp
    exact (lt_irrefl 0) hp
  obtain ⟨ρ,h0,hC,hSlope,hGerm,hRange⟩ :=
    other_end_actual_transverse_immersion_produces_cut_defining_function c x hc k hi hT hDim
  refine ⟨ρ,h0,hC,hSlope,?_,hGerm,hRange⟩
  rw [hk',map_smul,hSlope,smul_eq_mul,mul_one]

end
end EMClassification
#print axioms EMClassification.other_end_actual_spacelike_sweep_height_normalized_by_same_null