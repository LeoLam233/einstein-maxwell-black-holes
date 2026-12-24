import C30RSeatSpin.OriginalPhysicalTheSameLiteralCountedSphericalWriterPaysItsTwoActualLapseTracesFromOneNormalizedCofinalBookR4

/-! A fixed true normalized receiver may read a different numerical
depth from its old marked log collar. One actual cofinal incidence
is enough: the compact slab between the receiver's first physical cut
and any proposed later cut has bounded old depth in the same room.
The original lapse trace then holds on every sufficiently deep point
of the unchanged old collar, with no equality of the two radii. -/
namespace EMClassification.Tod4
open Set Filter Topology
open scoped Topology
noncomputable section
set_option autoImplicit false

theorem any_fixed_actual_normalized_end_chart_is_arbitrarily_deep_on_its_own_original_marked_log_room
    {X I Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [CompactSpace Y]
    (C : ActualGraphNativeLogClockCollars X I) (i : I)
    (e : OpenPartialHomeomorph X (ℝ×Y)) (lo cut : ℝ) (early : lo<cut)
    (src : e.source⊆(C.room i : Set X))
    (target : e.target=Ioi lo×ˢ(univ : Set Y))
    (cofinal : ∃ b,C.start i≤b ∧ (C.above i b : Set X)⊆e.symm '' (Ioi cut×ˢ(univ:Set Y))) :
    ∀ a : ℝ,∃ b : ℝ,∀q∈(C.room i : Set X),b<C.depth i q→q∈e.source ∧ a<(e q).1 := by
  obtain ⟨base,_,large⟩ := cofinal
  intro a
  let S := Icc cut (max cut a)×ˢ(univ : Set Y)
  have tgt : S⊆e.target := by
    intro y hy
    rw [target]
    exact ⟨early.trans_le hy.1.1,hy.2⟩
  let K := e.symm '' S
  have Kc : IsCompact K :=
    (isCompact_Icc.prod isCompact_univ).image_of_continuousOn (e.continuousOn_symm.mono tgt)
  have sto : K⊆(C.room i : Set X) := by
    rintro q ⟨y,hy,rfl⟩
    exact src (e.map_target (tgt hy))
  obtain ⟨M,hM⟩ := (Kc.image_of_continuousOn ((C.continuousDepth i).mono sto)).bddAbove
  refine ⟨max base M,?_⟩
  intro q qr qd
  have above : q∈(C.above i base : Set X) := ⟨qr,(le_max_left _ _).trans_lt qd⟩
  obtain ⟨y,hy,eq⟩ := large above
  have hyT : y∈e.target := by
    rw [target]
    exact ⟨early.trans hy.1,hy.2⟩
  have qs : q∈e.source := eq ▸ e.map_target hyT
  have read : e q=y := by rw [←eq,e.right_inv hyT]
  refine ⟨qs,?_⟩
  rw [read]
  by_contra! no
  have yS : y∈S := ⟨⟨hy.1.le,no.trans (le_max_right _ _)⟩,hy.2⟩
  have dK : C.depth i q∈C.depth i '' K := ⟨q,⟨y,yS,eq⟩,rfl⟩
  exact (not_lt_of_ge (hM dK)) ((le_max_right _ _).trans_lt qd)

theorem the_actual_normalized_Jacobi_trace_transfers_to_every_deep_point_of_the_same_original_log_clock_room
    {X I Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [CompactSpace Y]
    (C : ActualGraphNativeLogClockCollars X I) (i : I)
    (e : OpenPartialHomeomorph X (ℝ×Y)) (lo cut : ℝ) (early : lo<cut)
    (src : e.source⊆(C.room i : Set X))
    (target : e.target=Ioi lo×ˢ(univ : Set Y))
    (cofinal : ∃ b,C.start i≤b ∧ (C.above i b : Set X)⊆e.symm '' (Ioi cut×ˢ(univ:Set Y)))
    (N : X→ℝ) (trace : ∀ε>0,∃d:ℝ,∀q∈e.source,d<(e q).1→|N q|<ε) :
    ∀ε>0,∃ t : ℝ,∀q∈(C.room i : Set X),t<C.depth i q→|N q|<ε := by
  intro ε ep
  obtain ⟨d,small⟩ := trace ε ep
  obtain ⟨t,deep⟩ :=
    any_fixed_actual_normalized_end_chart_is_arbitrarily_deep_on_its_own_original_marked_log_room
      C i e lo cut early src target cofinal d
  exact ⟨t,fun q qr qd=>small q (deep q qr qd).1 (deep q qr qd).2⟩

#print axioms any_fixed_actual_normalized_end_chart_is_arbitrarily_deep_on_its_own_original_marked_log_room
#print axioms the_actual_normalized_Jacobi_trace_transfers_to_every_deep_point_of_the_same_original_log_clock_room
end
end EMClassification.Tod4
