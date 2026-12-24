import TOD6_OTHER_END_ACTUAL_ORIGINAL_MARKED_COFINAL_CORE
import TOD6_OTHER_END_ACTUAL_TRUNCATED_SEPARATED_CUT_COMPACT_FROM_FINITE_CORE
import TOD6_OTHER_END_ACTUAL_SELECTED_MATCHES_FINITE_SITE_COFINALLY_R4
open Set Filter Function
open scoped Topology Manifold
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
  [MeasurableSpace M] [BorelSpace M]
namespace ClassificationInput

/-- The explicit compact-core interpretation of the manuscript and
the conclusion of the nonselected-site exclusion are kept as separate
receipts. Together they supply the same actual separated compact cut. -/
theorem other_end_actual_known_cofinal_core_and_bounded_other_sites_truncate
    (H : ClassificationInput (M:=M) (S:=S)) (hCore : H.OriginalMarkedCofinalCore)
    (x₀ : H.outside) (r : ℝ)
    (i : Fin H.endCount) (c₀ : ℝ)
    (hFit : endTail (H.finiteEnds i).ι c₀ ⊆ endTail H.selectedEnd.ι r)
    (hB : ∀ j : Fin H.endCount, j ≠ i → ∃ c : ℝ,
      ∀ u : SpaceModel, (H.finiteEnds j).R₀ < ‖u‖ →
        (∃ p ∈ H.cutComponent x₀, p.val = (H.finiteEnds j).ι u) → ‖u‖ ≤ c) :
    IsCompact (closure {l : OriginalExteriorSideGerm (originalExteriorSideLabels H.outside) |
      (∃ p ∈ H.cutComponent x₀, l.point = p.val) ∧ l.point ∉ endTail H.selectedEnd.ι r}) := by
  classical
  obtain ⟨c,hc,hCompact⟩ := H.original_marked_cofinal_core_extends_to_all_later_cutoffs hCore
  let R := fun j : Fin H.endCount => if hj : j = i then c₀ else Classical.choose (hB j hj)
  let b := fun j : Fin H.endCount => max (c j) (R j)
  let C := closure (range H.cut.inclusion)
  let K := C \ ⋃ j, endTail (H.finiteEnds j).ι (b j)
  have hK : IsCompact K := hCompact b (fun j => le_max_left _ _)
  have hCover : C ⊆ K ∪ ⋃ j, endTail (H.finiteEnds j).ι (b j) := by
    intro p hp
    by_cases h : p ∈ ⋃ j, endTail (H.finiteEnds j).ι (b j)
    · exact Or.inr h
    · exact Or.inl ⟨hp,h⟩
  have hi : endTail (H.finiteEnds i).ι (b i) ⊆ endTail H.selectedEnd.ι r := by
    rintro p ⟨u,hu,he⟩
    apply hFit
    have h₀ : c₀ ≤ b i := by
      change c₀ ≤ max (c i) (R i)
      simpa only [R,dite_eq_left rfl] using (le_max_right (c i) (R i))
    exact ⟨u,h₀.trans_lt hu,he⟩
  have hNo : ∀ j, j ≠ i → ∀ x ∈ endTail (H.finiteEnds j).ι (b j),
      ∀ p ∈ H.cutComponent x₀, p.val ≠ x := by
    rintro j hj x ⟨u,hu,he⟩ p hp hEq
    have h₁ : c j ≤ b j := le_max_left _ _
    have h₂ : Classical.choose (hB j hj) ≤ b j := by
      change Classical.choose (hB j hj) ≤ max (c j) (R j)
      simpa only [R,dite_eq_right hj] using (le_max_right (c j) (R j))
    have hD := Classical.choose_spec (hB j hj) u ((hc j).trans (h₁.trans_lt hu))
      ⟨p,hp,hEq.trans he.symm⟩
    exact (not_lt_of_ge hD) (h₂.trans_lt hu)
  exact H.other_end_actual_same_finite_core_gives_compact_truncated_separated_cut x₀ i r b K hK hCover hi hNo

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_known_cofinal_core_and_bounded_other_sites_truncate
