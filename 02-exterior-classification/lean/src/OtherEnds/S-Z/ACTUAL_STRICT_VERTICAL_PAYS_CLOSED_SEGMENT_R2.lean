import TOD6_OTHER_END_ACTUAL_PROJECTED_ROOT_LIFTS_AND_COVERS_COMPONENT
open Set Filter Function
open scoped Topology
namespace EMClassification
noncomputable section

/-- The original strict epigraph supplies the labelled closed vertical
segment, using a one-sided true approach at the bottom. -/
theorem other_end_actual_strict_vertical_side_pays_closed_segment
    {M : Type*} [TopologicalSpace M] (A W : Set M) (F : ℝ → M) (a c : ℝ)
    (hac : a < c) (hF : ContinuousOn F (Icc a c)) (hW : MapsTo F (Icc a c) W)
    (hA : MapsTo F (Ioc a c) A) :
    MapsTo F (Icc a c) (closure A ∩ W) := by
  intro t ht
  refine ⟨?_,hW ht⟩
  rcases ht.1.eq_or_lt with rfl|h
  · have _ : NeBot (𝓝[Ioc a c] a) := mem_closure_iff_nhdsWithin_neBot.mp (by
      rw [closure_Ioc hac.ne]
      exact ⟨le_rfl,hac.le⟩)
    have hC : Tendsto F (𝓝[Ioc a c] a) (𝓝 (F a)) :=
      (hF a ht).mono_left (nhdsWithin_mono _ Ioc_subset_Icc_self)
    have hNear : ∀ᶠ s in 𝓝[Ioc a c] a, s ∈ Ioc a c := self_mem_nhdsWithin
    exact isClosed_closure.mem_of_tendsto hC (hNear.mono fun _ hs => subset_closure (hA hs))
  · exact subset_closure (hA ⟨h,ht.2⟩)

end
end EMClassification
#print axioms EMClassification.other_end_actual_strict_vertical_side_pays_closed_segment
