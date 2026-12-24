import TOD6_OTHER_END_ACTUAL_UNIFORM_CAP_SAME_TWO_SIGNED_ROOT_ROOM_R3
open Set Filter
open scoped Topology
namespace EMClassification
noncomputable section

/-- At the graph of the larger root, exactly the later signed sheet is
active, or both are active at a genuine tie. This uses the physical
vertical line already chosen for the original projected room. -/
theorem other_end_actual_max_root_has_exact_active_constraints
    (a b s t : ℝ) (f g : ℝ → ℝ)
    (hs : s ∈ Ioo a b) (ht : t ∈ Ioo a b)
    (hf : f s = 0) (hg : g t = 0)
    (hF : StrictMonoOn f (Ioo a b)) (hG : StrictMonoOn g (Ioo a b)) :
    max s t ∈ Ioo a b ∧
    (t < s → f (max s t) = 0 ∧ 0 < g (max s t)) ∧
    (s < t → 0 < f (max s t) ∧ g (max s t) = 0) ∧
    (s = t → f (max s t) = 0 ∧ g (max s t) = 0) := by
  refine ⟨⟨hs.1.trans_le (le_max_left _ _),max_lt hs.2 ht.2⟩,?_,?_,?_⟩
  · intro h
    rw [max_eq_left h.le]
    exact ⟨hf,hg ▸ hG ht hs h⟩
  · intro h
    rw [max_eq_right h.le]
    exact ⟨hf ▸ hF hs ht h,hg⟩
  · intro h
    rw [max_eq_left h.symm.le]
    exact ⟨hf,by rwa [h]⟩

/-- The inactive constraint stays positive near a strictly later root,
so a two-inequality room is a one-sheet room at that same point. -/
theorem other_end_actual_active_constraint_germ_drops_strictly_inactive
    {X : Type*} [TopologicalSpace X] (x : X) (A : Set X) (f g : X → ℝ)
    (h : ∀ᶠ y in 𝓝 x, y ∈ A ↔ 0 < f y ∧ 0 < g y)
    (hg : ContinuousAt g x) (hgp : 0 < g x) :
    ∀ᶠ y in 𝓝 x, y ∈ A ↔ 0 < f y := by
  filter_upwards [h,hg.tendsto.eventually (Ioi_mem_nhds hgp)] with y hy hg'
  exact hy.trans ⟨And.left,fun h' => ⟨h',hg'⟩⟩

end
end EMClassification
#print axioms EMClassification.other_end_actual_max_root_has_exact_active_constraints
#print axioms EMClassification.other_end_actual_active_constraint_germ_drops_strictly_inactive
