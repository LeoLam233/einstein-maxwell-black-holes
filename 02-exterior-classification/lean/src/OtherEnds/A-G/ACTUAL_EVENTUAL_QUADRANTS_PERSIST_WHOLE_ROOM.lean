import TOD6_HORIZON_ACTUAL_SEPARATED_PERSISTENT_TWO_QUADRANT_LABELS_R2
open Set Filter
open scoped Topology
namespace EMClassification
noncomputable section
variable {X Y Z : Type*} [TopologicalSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- Keep the same two actual exterior charts throughout one open
window: each nearby basepoint gets precisely these sides as labels. -/
theorem other_end_actual_eventual_original_quadrants_persist_on_whole_room
    (E : Set X) (p : X)
    (a : OpenPartialHomeomorph X (Y × (ℝ × ℝ)))
    (b : OpenPartialHomeomorph X (Z × (ℝ × ℝ)))
    (ha : p ∈ a.source) (hb : p ∈ b.source) (v : X → ℝ)
    (h : ∀ᶠ w in 𝓝 p,
      (w ∈ E → v w ≠ 0) ∧
      (a w ∈ originalCornerPositiveQuadrant ↔ 0 < v w ∧ w ∈ E) ∧
      (b w ∈ originalCornerPositiveQuadrant ↔ v w < 0 ∧ w ∈ E)) :
    ∃ U : Set X, IsOpen U ∧ p ∈ U ∧ U ⊆ a.source ∧ U ⊆ b.source ∧
      ∀ q ∈ U, ∃ B : OriginalLocalExteriorBranchPair E q,
        B.pos = U ∩ a ⁻¹' originalCornerPositiveQuadrant ∧
        B.neg = U ∩ b ⁻¹' originalCornerPositiveQuadrant := by
  rcases mem_nhds_iff.mp h with ⟨W,hW,hWo,hWp⟩
  let U := (W ∩ a.source) ∩ b.source
  have hU : IsOpen U := (hWo.inter a.open_source).inter b.open_source
  have hA : U ⊆ a.source := fun _ hx => hx.1.2
  have hB : U ⊆ b.source := fun _ hx => hx.2
  refine ⟨U,hU,⟨⟨hWp,ha⟩,hb⟩,hA,hB,fun q hq => ?_⟩
  apply original_local_labelled_branch_pair_from_two_actual_quadrant_charts E q U hU hq a b hA hB
  · intro w hw hab
    obtain ⟨_,hP,hN⟩ := hW hw.1.1
    exact (not_lt_of_ge (le_of_lt ((hP.mp hab.1).1))) (hN.mp hab.2).1
  · intro w hw
    obtain ⟨hne,hP,hN⟩ := hW hw.1.1
    constructor
    · intro hwE
      rcases lt_or_gt_of_ne (hne hwE) with hv|hv
      · exact Or.inr (hN.mpr ⟨hv,hwE⟩)
      · exact Or.inl (hP.mpr ⟨hv,hwE⟩)
    · intro hq
      exact hq.elim (fun hq => (hP.mp hq).2) (fun hq => (hN.mp hq).2)

end
end EMClassification
#print axioms EMClassification.other_end_actual_eventual_original_quadrants_persist_on_whole_room
