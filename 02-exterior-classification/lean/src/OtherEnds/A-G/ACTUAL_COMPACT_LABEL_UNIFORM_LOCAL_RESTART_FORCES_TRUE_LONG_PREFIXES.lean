import TOD6_OTHER_END_ACTUAL_TIMED_PHASE_PREFIX_RESTART_UNBOUNDED_R4
open Set Filter Function Topology
namespace EMClassification
noncomputable section
variable {X : Type*} [TopologicalSpace X]

/-- Arbitrarily long honest prefixes follow from local two-sided restart
with a uniform duration near each labelled endpoint of a compact slab.
No compatibility between two independently chosen long prefixes and no
globally selected phase flow is assumed. Only the single prefix that is
being extended must keep its original path and sign. -/
theorem other_end_actual_compact_label_local_restart_lengths_force_arbitrarily_long_matched_prefixes
    (P : ℝ → X → Prop)
    (first : ∃ t > 0, ∃ x, P t x)
    (slab : ∀ B > 0, ∃ K : Set X, IsCompact K ∧
      (∀ t > 0, t ≤ B → ∀ x, P t x → x ∈ K) ∧
      ∀ x ∈ K, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ ∃ δ > 0,
        ∀ t > 0, t ≤ B → ∀ y ∈ U, P t y →
          ∃ t' ≥ t+δ, ∃ y', P t' y') :
    ∀ T : ℝ, ∃ t > T, ∃ x, P t x := by
  classical
  let D : Set ℝ := {t | 0<t ∧ ∃ x, P t x}
  obtain ⟨a,ha,x₀,h₀⟩ := first
  have haD : a∈D := ⟨ha,x₀,h₀⟩
  have hD : D.Nonempty := ⟨a,haD⟩
  have hU : ¬ BddAbove D := by
    intro hBd
    let B := sSup D
    have hB : 0<B := ha.trans_le (le_csSup hBd haD)
    obtain ⟨K,hK,hIn,hExt⟩ := slab B hB
    choose U openU memU δ posδ extU using (fun z : K => hExt z.val z.property)
    have hCover : K ⊆ ⋃ z : K, U z := fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,memU ⟨x,hx⟩⟩
    obtain ⟨F,hF⟩ := hK.elim_finite_subcover U openU hCover
    have hMin : ∀ E : Finset K, ∃ ε > 0, ∀ p ∈ E, ε ≤ δ p := by
      intro E
      induction E using Finset.induction_on with
      | empty => exact ⟨1,zero_lt_one,by simp⟩
      | @insert z E _ ih =>
        obtain ⟨e,he,hL⟩ := ih
        refine ⟨min (δ z) e,lt_min (posδ z) he,?_⟩
        intro p hp
        rcases Finset.mem_insert.mp hp with hp|hp
        · subst p; exact min_le_left _ _
        · exact (min_le_right _ _).trans (hL p hp)
    obtain ⟨ε,hε,hE⟩ := hMin F
    obtain ⟨t,htD,ht⟩ := exists_lt_of_lt_csSup hD (show B-ε/2 < B by linarith only [hε])
    obtain ⟨ht₀,y,hy⟩ := htD
    have htb : t ≤ B := le_csSup hBd (show t∈D from ⟨ht₀,y,hy⟩)
    obtain ⟨z,hz⟩ := mem_iUnion.mp (hF (hIn t ht₀ htb y hy))
    obtain ⟨hzF,hyU⟩ := mem_iUnion.mp hz
    obtain ⟨t',ht',y',hy'⟩ := extU z t ht₀ htb y hyU hy
    have hε' := hE z hzF
    have hbig : B<t' := by linarith only [ht,ht',hε,hε']
    exact hbig.not_ge (le_csSup hBd (show t'∈D from ⟨hB.trans hbig,y',hy'⟩))
  intro T
  by_contra! hn
  apply hU
  exact ⟨T,fun t ht => le_of_not_gt (fun hgt => by
    obtain ⟨x,hx⟩ := ht.2
    exact hn t hgt x hx)⟩

end
end EMClassification
#print axioms EMClassification.other_end_actual_compact_label_local_restart_lengths_force_arbitrarily_long_matched_prefixes
