import C30RTod5TheActualMarkedTruncationBuildsItsOwnClosedShellRosterFromTheFullPhysicalRadialGapR3

namespace EMClassification.Tod4
open Set Function Topology
open scoped Topology

/-- The fixed comparison core uses a separately chosen physical depth for each
of its original end charts. P is the actual open retained page of a later
filling. Its image is compact, every originally strictly retained point is
interior, and there are no additional frontier points from the filling chart.
The point on a frontier is read in the original angular chart, not on a cap. -/
theorem c30rTod5_the_actual_retained_positive_page_has_no_comparison_frontier_except_its_own_original_fixed_logarithmic_layers
    {Q X I : Type*} [TopologicalSpace Q] [TopologicalSpace X] [T2Space X]
    [Fintype I] {Y : I → Type*} [∀ i, TopologicalSpace (Y i)]
    (e : ∀ i, OpenPartialHomeomorph Q (ℝ × Y i)) (s : I → ℝ)
    (high : ∀ i, IsClosed {q : Q | q ∈ (e i).source ∧ s i ≤ (e i q).1})
    (P : OpenPartialHomeomorph Q X)
    (compact : IsCompact (c30rTod5SameOriginalCut e s))
    (retained : c30rTod5SameOriginalCut e s ⊆ P.source) :
    let K := c30rTod5SameOriginalCut e s
    IsCompact (P '' K) ∧
    (∀ q, (∀ i, q ∈ (e i).source → (e i q).1 < s i) → P q ∈ interior (P '' K)) ∧
    ∀ x ∈ frontier (P '' K), ∃ (i : I) (y : Y i), (s i, y) ∈ (e i).target ∧
      (e i).symm (s i, y) ∈ K ∧ x = P ((e i).symm (s i, y)) := by
  intro K
  let W : Set Q := (⋃ i, {q : Q | q ∈ (e i).source ∧ s i ≤ (e i q).1})ᶜ
  have Wopen : IsOpen W := (isClosed_iUnion_of_finite high).isOpen_compl
  have WK : W ⊆ K := by
    intro q qW bad
    obtain ⟨i, hs, hd⟩ := mem_iUnion.mp bad
    exact qW (mem_iUnion.mpr ⟨i, hs, hd.le⟩)
  have Wint : P '' W ⊆ interior (P '' K) :=
    interior_maximal (image_mono WK) (P.isOpen_image_of_subset_source Wopen (WK.trans retained))
  have Cp : IsCompact (P '' K) := compact.image_of_continuousOn (P.continuousOn.mono retained)
  refine ⟨Cp, ?_, ?_⟩
  · intro q qs
    apply Wint
    refine ⟨q, ?_, rfl⟩
    intro h
    obtain ⟨i, hs, hd⟩ := mem_iUnion.mp h
    exact (not_le.mpr (qs i hs)) hd
  · intro x fx
    have xK : x ∈ P '' K := by
      have h : x ∈ closure (P '' K) := fx.1
      rwa [Cp.isClosed.closure_eq] at h
    obtain ⟨q, qK, rfl⟩ := xK
    have notW : q ∉ W := fun qw => fx.2 (Wint ⟨q, qw, rfl⟩)
    have away : q ∈ ⋃ i, {z : Q | z ∈ (e i).source ∧ s i ≤ (e i z).1} := not_not.mp notW
    obtain ⟨i, qS, deep⟩ := mem_iUnion.mp away
    have atMost : (e i q).1 ≤ s i := le_of_not_gt (fun d => qK (mem_iUnion.mpr ⟨i, qS, d⟩))
    let y := (e i q).2
    have same : (s i, y) = e i q := Prod.ext (le_antisymm atMost deep).symm rfl
    have write : (e i).symm (s i, y) = q := by rw [same, (e i).left_inv qS]
    refine ⟨i, y, ?_, ?_, congrArg P write.symm⟩
    · rw [same]
      exact (e i).map_source qS
    · rwa [write]

end EMClassification.Tod4

#print axioms EMClassification.Tod4.c30rTod5_the_actual_retained_positive_page_has_no_comparison_frontier_except_its_own_original_fixed_logarithmic_layers
