import C30RSeatSpin.OriginalPhysicalTheSameFiniteRegularCutIsCofinalInItsTrueOriginalLogarithmicEndR2
import C30RSeatSpin.OriginalPhysicalTheSameNormalizedLogAtlasSuppliesTheUnshiftedSpinDiracCollarsAndEveryActualCompactCut

/-! A change of genuine collar does not enlarge the compactness hypotheses:
the physically recut labels cover the old labels and each far portion
enters its specified true new open tail. -/
namespace EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open Set Function Filter Topology TopologicalSpace SpinEnd Tod4
open scoped Topology
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {Q I L:Type*} [TopologicalSpace Q] [Fintype I] [Fintype L]
  {Y:L→Type*} [∀l,TopologicalSpace (Y l)]

theorem c30rTod2_a_bounded_original_logarithmic_depth_has_one_compact_container
    (C:ActualGraphNativeLogClockCollars Q I)(i:I)(h:ℝ):
    ∃K:Set Q,IsCompact K ∧ {q:Q|q∈(C.room i:Set Q) ∧ C.depth i q≤h}⊆K:=by
  let B:=(⋃j,(C.above j (C.start j):Set Q))ᶜ
  let A:=(C.room i:Set Q)∩(C.depth i)⁻¹' Icc (C.start i) (max (C.start i) h)
  refine ⟨B∪A,C.initialComplement.union (C.compactSlab i _ (le_max_left _ _)),?_⟩
  intro q hq
  by_cases h₀:C.start i≤C.depth i q
  · exact Or.inr ⟨hq.1,h₀,hq.2.trans (le_max_right _ _)⟩
  · left
    intro hh
    obtain ⟨j,hj⟩:=mem_iUnion.mp hh
    by_cases eq:i=j
    · subst j
      exact h₀ hj.2.le
    · exact Set.disjoint_left.mp (C.separate i j eq) hq.1 hj.1

theorem c30rTod2_the_whole_true_recut_has_compact_original_complement_from_its_same_logarithmic_roster
    (C:ActualGraphNativeLogClockCollars Q I)(f:L→I)(surj:Surjective f)
    (A:∀l,ActualTopologicalProductCollar Q (Y l))(d:L→ℝ)
    (cofinal:∀l,∃h:ℝ,(C.above (f l) h:Set Q)⊆actualSpinTrueOpenTailAbovePhysicalHeight (A l) (d l)):
    IsCompact (originalDistinctAngularEndCut A d (Finset.univ:Finset L)):=by
  classical
  choose h forward using cofinal
  choose g hg using surj
  let u(i:I):=max (C.start i) (h (g i))
  have compact:=c30rTod5_the_old_native_log_clock_book_has_compact_complement_at_every_later_individual_depth C u
    (fun i=>le_max_left _ _)
  let K:=originalDistinctAngularEndCut A d (Finset.univ:Finset L)
  have equal:K=(⋃l,(actualSpinTrueOpenTailAbovePhysicalHeight (A l) (d l):Set Q))ᶜ:=by
    ext q
    constructor
    · intro qK qout
      obtain ⟨l,hit⟩:=mem_iUnion.mp qout
      obtain ⟨dom,deep⟩:=(actual_spin_membership_in_the_true_deep_collar_uses_the_actual_radial_coordinate
        (A l) (d l) q).mp hit
      exact (not_le_of_gt deep) (qK l (Finset.mem_univ _) dom)
    · intro outside l _ dom
      exact le_of_not_gt (fun deep=>outside (mem_iUnion.mpr ⟨l,
        (actual_spin_membership_in_the_true_deep_collar_uses_the_actual_radial_coordinate
          (A l) (d l) q).mpr ⟨dom,deep⟩⟩))
  have closed:IsClosed K:=by
    rw [equal]
    exact (isOpen_iUnion fun l=>(actualSpinTrueOpenTailAbovePhysicalHeight (A l) (d l)).isOpen).isClosed_compl
  apply compact.of_isClosed_subset closed
  intro q qK hit
  obtain ⟨i,hi⟩:=mem_iUnion.mp hit
  have wh:q∈C.above (f (g i)) (h (g i)):=by
    rw [hg i]
    have hu:u i<C.depth i q:=hi.2
    have hl:h (g i)≤u i:=le_max_right _ _
    exact ⟨hi.1,hl.trans_lt hu⟩
  exact (show q∈(⋃l,(actualSpinTrueOpenTailAbovePhysicalHeight (A l) (d l):Set Q))ᶜ from equal ▸ qK)
    (mem_iUnion.mpr ⟨g i,forward (g i) wh⟩)

end
end EMClassification.Tod3.SpinObstruction.C30RSeatSpin
#print axioms EMClassification.Tod3.SpinObstruction.C30RSeatSpin.c30rTod2_a_bounded_original_logarithmic_depth_has_one_compact_container
#print axioms EMClassification.Tod3.SpinObstruction.C30RSeatSpin.c30rTod2_the_whole_true_recut_has_compact_original_complement_from_its_same_logarithmic_roster
