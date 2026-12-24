import TOD6_HORIZON_ACTUAL_SEPARATED_TWO_QUADRANTS_KEEP_SIGN_GERMS_R2
open Set Filter
open scoped Topology
namespace EMClassification
noncomputable section
variable {X : Type*} [TopologicalSpace X]
variable {Y Z : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

theorem original_local_branch_pair_of_eventual_actual_exterior_sign_keeps_germs
    (E : Set X) (p : X)
    (a : OpenPartialHomeomorph X (Y × (ℝ × ℝ)))
    (b : OpenPartialHomeomorph X (Z × (ℝ × ℝ)))
    (ha : p ∈ a.source) (hb : p ∈ b.source)
    (v : X → ℝ)
    (h : ∀ᶠ w in 𝓝 p,
      (w ∈ E → v w ≠ 0) ∧
      (a w ∈ originalCornerPositiveQuadrant ↔ 0 < v w ∧ w ∈ E) ∧
      (b w ∈ originalCornerPositiveQuadrant ↔ v w < 0 ∧ w ∈ E)) :
    ∃ B : OriginalLocalExteriorBranchPair E p,
      (∀ᶠ w in 𝓝 p, w ∈ B.pos ↔ a w ∈ originalCornerPositiveQuadrant) ∧
      (∀ᶠ w in 𝓝 p, w ∈ B.neg ↔ b w ∈ originalCornerPositiveQuadrant) := by
  rcases mem_nhds_iff.mp h with ⟨W,hW,hWo,hWp⟩
  let U := (W ∩ a.source) ∩ b.source
  have hU : IsOpen U := (hWo.inter a.open_source).inter b.open_source
  have hp : p ∈ U := ⟨⟨hWp,ha⟩,hb⟩
  apply original_local_branch_pair_from_two_actual_quadrant_charts_keeps_sign_germs E p U hU hp a b
  · intro w hw; exact hw.1.2
  · intro w hw; exact hw.2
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
#print axioms EMClassification.original_local_branch_pair_of_eventual_actual_exterior_sign_keeps_germs