import TOD4_TOD5_S1_ACTUAL_SAME_ORIGINAL_SHORT_VERTICAL_CLASS_READS_BOTH_LOCAL_WEAK_HEIGHTS_IN_ONE_PHYSICAL_CLOCK_R2

open Set Filter Function Topology
open scoped Topology
namespace EMClassification.Tod4
noncomputable section

/-- The true contacts only need to lie in the common larger
native time room. When the fibre has positive gap, exact
visibility in the two rooms forces each weak endpoint into the
other *closed visible* interval. The retained original sides
then force the same height, even if the artificial caps in the
two larger time products differ. -/
theorem actualS1_same_true_vertical_weak_height_agrees_when_contacts_fit_the_common_larger_time_room
    {M : Type*} (P F D : Set M) (PF : Disjoint P F)
    (f g : ℝ→M) (J K : Set ℝ) (Jo : IsOpen J) (Ko : IsOpen K)
    (l₁ r₁ l₂ r₂ s₁ s₂ : ℝ) (gap₁ : l₁<r₁) (gap₂ : l₂<r₂)
    (rooms : Ioo l₁ r₁⊆J ∧ Ioo l₂ r₂⊆K)
    (Rf : ∀ t∈J,t∈Ioo l₁ r₁↔f t∈D) (Rg : ∀ t∈K,t∈Ioo l₂ r₂↔g t∈D)
    (same : ∀ t∈J∩K,f t=g t)
    (s₁I : s₁∈Icc l₁ r₁) (s₂I : s₂∈Icc l₂ r₂) (s₁J : s₁∈J∩K) (s₂J : s₂∈J∩K)
    (L₁ : ∀ t∈Ioo l₁ r₁,t<s₁→f t∈P) (R₁ : ∀ t∈Ioo l₁ r₁,s₁<t→f t∈F)
    (L₂ : ∀ t∈Ioo l₂ r₂,t<s₂→g t∈P) (R₂ : ∀ t∈Ioo l₂ r₂,s₂<t→g t∈F) :
    s₁=s₂ := by
  have openRoom : IsOpen (J∩K) := Jo.inter Ko
  have closed₁ : closure (Ioo l₁ r₁)=Icc l₁ r₁ := closure_Ioo gap₁.ne
  have closed₂ : closure (Ioo l₂ r₂)=Icc l₂ r₂ := closure_Ioo gap₂.ne
  have move₁ (t : ℝ) (T : t∈Ioo l₁ r₁) (U : t∈J∩K) : t∈Ioo l₂ r₂ := by
    apply (Rg t U.2).mpr
    rw [←same t U]
    exact (Rf t U.1).mp T
  have move₂ (t : ℝ) (T : t∈Ioo l₂ r₂) (U : t∈J∩K) : t∈Ioo l₁ r₁ := by
    apply (Rf t U.1).mpr
    rw [same t U]
    exact (Rg t U.2).mp T
  have S₁ : s₁∈Icc l₂ r₂ := by
    rw [←closed₂]
    apply mem_closure_iff_nhds.mpr
    intro B U
    have Z : s₁∈closure (Ioo l₁ r₁) := closed₁.symm ▸ s₁I
    obtain ⟨t,T,V⟩ := mem_closure_iff_nhds.mp Z _ (inter_mem U (openRoom.mem_nhds s₁J))
    exact ⟨t,T.1,move₁ t V T.2⟩
  have S₂ : s₂∈Icc l₁ r₁ := by
    rw [←closed₁]
    apply mem_closure_iff_nhds.mpr
    intro B U
    have Z : s₂∈closure (Ioo l₂ r₂) := closed₂.symm ▸ s₂I
    obtain ⟨t,T,V⟩ := mem_closure_iff_nhds.mp Z _ (inter_mem U (openRoom.mem_nhds s₂J))
    exact ⟨t,T.1,move₂ t V T.2⟩
  exact actualS1_true_visible_weak_height_agrees_across_native_clock_overlap P F PF f g
    l₁ r₁ l₂ r₂ s₁ s₂ ⟨s₁I,S₁⟩ ⟨S₂,s₂I⟩
    (fun t T=>same t ⟨rooms.1 T.1,rooms.2 T.2⟩) L₁ R₁ L₂ R₂

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_same_true_vertical_weak_height_agrees_when_contacts_fit_the_common_larger_time_room
