import TOD6_OTHER_END_ACTUAL_TWO_HEIGHTS_MAX_LIPSCHITZ_R2
open Set Filter Function
open scoped Topology
namespace EMClassification
noncomputable section
variable {Y : Type*}

/-- The true common inward side of the two original constraints opens
above their maximum. Its boundary is not a doubled copy of the overlap. -/
theorem other_end_two_original_height_constraints_open_the_projected_side
    (U : Set Y) (b₁ b₂ : Y → ℝ) (lo hi : ℝ)
    (h : ∀ y ∈ U, lo < max (b₁ y) (b₂ y) ∧ max (b₁ y) (b₂ y) < hi)
    (Ω : Set (ℝ × Y))
    (hΩ : ∀ y ∈ U, ∀ t ∈ Ioo lo hi, (t,y) ∈ Ω ↔ b₁ y < t ∧ b₂ y < t) :
    U ⊆ Prod.snd '' Ω ∧
      ∀ y ∈ U, (max (b₁ y) (b₂ y),y) ∉ Ω ∧
        ∀ᶠ t in 𝓝[>] (max (b₁ y) (b₂ y)), (t,y) ∈ Ω := by
  constructor
  · intro y hy
    obtain ⟨hc₀,hc₁⟩ := h y hy
    let t := (max (b₁ y) (b₂ y)+hi)/2
    have ht : max (b₁ y) (b₂ y) < t ∧ t < hi := by dsimp [t]; constructor <;> linarith
    exact ⟨(t,y),(hΩ y hy t ⟨hc₀.trans ht.1,ht.2⟩).mpr (max_lt_iff.mp ht.1),rfl⟩
  · intro y hy
    obtain ⟨hc₀,hc₁⟩ := h y hy
    let m := max (b₁ y) (b₂ y)
    refine ⟨?_,?_⟩
    · intro hMem
      exact (lt_irrefl m) (max_lt_iff.mpr ((hΩ y hy m ⟨hc₀,hc₁⟩).mp hMem))
    · filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (Iio_mem_nhds hc₁)] with t ht ht'
      exact (hΩ y hy t ⟨hc₀.trans ht,ht'⟩).mpr (max_lt_iff.mp ht)

end
end EMClassification
#print axioms EMClassification.other_end_two_original_height_constraints_open_the_projected_side


