import TOD4_S1_ACTUAL_VISIBLE_WEAK_HEIGHT_FROM_OLD_SIDES
import TOD4_S1_ACTUAL_SHORT_VERTICAL_QUOTIENT_TRANSITION_SMOOTH_R2

open Set Filter Function
open scoped Topology
namespace EMClassification.Tod4
noncomputable section

/-- Two visible vertical rooms need not have identical artificial
top or bottom bounds. Their genuine weak height agrees whenever
both chosen heights lie in the common closed clock span and the
actual physical future/past readings there coincide. The collapsed
corner is included without identifying any extra side. -/
theorem actualS1_true_visible_weak_height_agrees_across_native_clock_overlap
    {M : Type*} (P F : Set M) (PF : Disjoint P F)
    (e₁ e₂ : ℝ→M) (l₁ r₁ l₂ r₂ s₁ s₂ : ℝ)
    (H₁ : s₁∈Icc l₁ r₁∩Icc l₂ r₂) (H₂ : s₂∈Icc l₁ r₁∩Icc l₂ r₂)
    (read : ∀ t∈Ioo l₁ r₁∩Ioo l₂ r₂,e₁ t=e₂ t)
    (L₁ : ∀ t∈Ioo l₁ r₁,t<s₁→e₁ t∈P)
    (R₁ : ∀ t∈Ioo l₁ r₁,s₁<t→e₁ t∈F)
    (L₂ : ∀ t∈Ioo l₂ r₂,t<s₂→e₂ t∈P)
    (R₂ : ∀ t∈Ioo l₂ r₂,s₂<t→e₂ t∈F) :
    s₁=s₂ := by
  rcases lt_trichotomy s₁ s₂ with H|H|H
  · obtain ⟨u,U,V⟩ := exists_between H
    have A : u∈Ioo l₁ r₁ := ⟨H₁.1.1.trans_lt U,V.trans_le H₂.1.2⟩
    have B : u∈Ioo l₂ r₂ := ⟨H₁.2.1.trans_lt U,V.trans_le H₂.2.2⟩
    exact (Set.disjoint_left.mp PF ((read u ⟨A,B⟩).symm ▸ L₂ u B V) (R₁ u A U)).elim
  · exact H
  · obtain ⟨u,U,V⟩ := exists_between H
    have A : u∈Ioo l₁ r₁ := ⟨H₂.1.1.trans_lt U,V.trans_le H₁.1.2⟩
    have B : u∈Ioo l₂ r₂ := ⟨H₂.2.1.trans_lt U,V.trans_le H₁.2.2⟩
    exact (Set.disjoint_left.mp PF (L₁ u A V) ((read u ⟨A,B⟩).symm ▸ R₂ u B U)).elim

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_true_visible_weak_height_agrees_across_native_clock_overlap