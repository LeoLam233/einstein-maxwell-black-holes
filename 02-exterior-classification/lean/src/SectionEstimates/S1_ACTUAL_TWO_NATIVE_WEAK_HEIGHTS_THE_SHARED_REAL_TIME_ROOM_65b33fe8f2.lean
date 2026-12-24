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
theorem actualS1_same_true_vertical_weak_height_agrees_even_when_only_the_contacts_fit_the_shared_time_room
    {M : Type*} (P F D : Set M) (PF : Disjoint P F)
    (f g : ℝ→M) (J K : Set ℝ) (Jo : IsOpen J) (Ko : IsOpen K)
    (l₁ r₁ l₂ r₂ s₁ s₂ : ℝ) (gap₁ : l₁<r₁) (gap₂ : l₂<r₂)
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
  apply le_antisymm
  · by_contra n
    have NE : s₂<s₁ := lt_of_not_ge n
    have Z : s₂∈closure (Ioo s₂ s₁) := by rw [closure_Ioo NE.ne]; exact ⟨le_rfl,NE.le⟩
    obtain ⟨t,T,B⟩ := mem_closure_iff_nhds.mp Z _ (openRoom.mem_nhds s₂J)
    have I₁ : t∈Ioo l₁ r₁ := ⟨S₂.1.trans_lt B.1,B.2.trans_le s₁I.2⟩
    have I₂ : t∈Ioo l₂ r₂ := ⟨s₂I.1.trans_lt B.1,B.2.trans_le S₁.2⟩
    exact Set.disjoint_left.mp PF (L₁ t I₁ B.2) ((same t T).symm ▸ R₂ t I₂ B.1)
  · by_contra n
    have NE : s₁<s₂ := lt_of_not_ge n
    have Z : s₁∈closure (Ioo s₁ s₂) := by rw [closure_Ioo NE.ne]; exact ⟨le_rfl,NE.le⟩
    obtain ⟨t,T,B⟩ := mem_closure_iff_nhds.mp Z _ (openRoom.mem_nhds s₁J)
    have I₁ : t∈Ioo l₁ r₁ := ⟨s₁I.1.trans_lt B.1,B.2.trans_le S₂.2⟩
    have I₂ : t∈Ioo l₂ r₂ := ⟨S₁.1.trans_lt B.1,B.2.trans_le s₂I.2⟩
    exact Set.disjoint_left.mp PF (L₂ t I₂ B.2) (same t T ▸ R₁ t I₁ B.1)

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_same_true_vertical_weak_height_agrees_even_when_only_the_contacts_fit_the_shared_time_room
