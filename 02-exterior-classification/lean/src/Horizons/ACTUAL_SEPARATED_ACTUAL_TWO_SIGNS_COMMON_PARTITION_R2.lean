import TOD6_HORIZON_ACTUAL_SEPARATED_PAIR_EVENTUAL_ACTUAL_SIGN_R2
open Set Filter
open scoped Topology
namespace EMClassification
noncomputable section
variable {X : Type*} [TopologicalSpace X]
variable {Y Z : Type*} [TopologicalSpace Y]
  [TopologicalSpace Z]

theorem original_actual_same_two_signs_produce_common_open_chart_partition
    (E : Set X) (p : X)
    (a : OpenPartialHomeomorph X (Y × (ℝ × ℝ)))
    (b : OpenPartialHomeomorph X (Z × (ℝ × ℝ)))
    (ha : p ∈ a.source) (hb : p ∈ b.source) (v : X → ℝ)
    (h : ∀ᶠ w in 𝓝 p,
      (w ∈ E → v w ≠ 0) ∧
      (a w ∈ originalCornerPositiveQuadrant ↔ 0 < v w ∧ w ∈ E) ∧
      (b w ∈ originalCornerPositiveQuadrant ↔ v w < 0 ∧ w ∈ E)) :
    ∃ U : Set X, IsOpen U ∧ p ∈ U ∧ U ⊆ a.source ∧ U ⊆ b.source ∧
      (∀ w ∈ U, ¬(a w ∈ originalCornerPositiveQuadrant ∧ b w ∈ originalCornerPositiveQuadrant)) ∧
      ∀ w ∈ U, w ∈ E ↔ a w ∈ originalCornerPositiveQuadrant ∨ b w ∈ originalCornerPositiveQuadrant := by
  rcases mem_nhds_iff.mp h with ⟨W,hW,hWo,hWp⟩
  let U := (W ∩ a.source) ∩ b.source
  have hU : IsOpen U := (hWo.inter a.open_source).inter b.open_source
  have hp : p ∈ U := ⟨⟨hWp,ha⟩,hb⟩
  refine ⟨U,hU,hp,(fun _ hw => hw.1.2),(fun _ hw => hw.2),?_,?_⟩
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
#print axioms EMClassification.original_actual_same_two_signs_produce_common_open_chart_partition