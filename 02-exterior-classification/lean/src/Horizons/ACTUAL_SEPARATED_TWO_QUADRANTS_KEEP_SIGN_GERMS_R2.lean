import TOD6_HORIZON_ACTUAL_SEPARATED_PHYSICAL_EXTERIOR_BRANCH_PAIR
import TOD6_HORIZON_ACTUAL_SEPARATED_WRITTEN_QUADRANT_COFINAL_R2
open Set Filter
open scoped Topology
namespace EMClassification
noncomputable section
variable {X : Type*} [TopologicalSpace X]
variable {Y Z : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

theorem original_local_branch_pair_from_two_actual_quadrant_charts_keeps_sign_germs
    (E : Set X) (p : X) (U : Set X) (hU : IsOpen U) (hp : p ∈ U)
    (a : OpenPartialHomeomorph X (Y × (ℝ × ℝ))) (b : OpenPartialHomeomorph X (Z × (ℝ × ℝ)))
    (hA : U ⊆ a.source) (hB : U ⊆ b.source)
    (hDis : ∀ w ∈ U, ¬(a w ∈ originalCornerPositiveQuadrant ∧ b w ∈ originalCornerPositiveQuadrant))
    (hIs : ∀ w ∈ U, w ∈ E ↔ a w ∈ originalCornerPositiveQuadrant ∨ b w ∈ originalCornerPositiveQuadrant) :
    ∃ B : OriginalLocalExteriorBranchPair E p,
      (∀ᶠ w in 𝓝 p, w ∈ B.pos ↔ a w ∈ originalCornerPositiveQuadrant) ∧
      (∀ᶠ w in 𝓝 p, w ∈ B.neg ↔ b w ∈ originalCornerPositiveQuadrant) := by
  let A := a.restrOpen U hU
  let B := b.restrOpen U hU
  let P := U ∩ a ⁻¹' (originalCornerPositiveQuadrant : Set (Y × (ℝ × ℝ)))
  let Q := U ∩ b ⁻¹' (originalCornerPositiveQuadrant : Set (Z × (ℝ × ℝ)))
  have hAS : A.source = U := inter_eq_right.mpr hA
  have hBS : B.source = U := inter_eq_right.mpr hB
  have hP (w : X) (hw : w ∈ A.source) : w ∈ P ↔ A w ∈ originalCornerPositiveQuadrant := by
    rw [hAS] at hw
    change (w ∈ U ∧ a w ∈ originalCornerPositiveQuadrant) ↔ (a.restrOpen U hU) w ∈ originalCornerPositiveQuadrant
    rw [OpenPartialHomeomorph.coe_restrOpen]
    exact ⟨fun h => h.2,fun h => ⟨hw,h⟩⟩
  have hQ (w : X) (hw : w ∈ B.source) : w ∈ Q ↔ B w ∈ originalCornerPositiveQuadrant := by
    rw [hBS] at hw
    change (w ∈ U ∧ b w ∈ originalCornerPositiveQuadrant) ↔ (b.restrOpen U hU) w ∈ originalCornerPositiveQuadrant
    rw [OpenPartialHomeomorph.coe_restrOpen]
    exact ⟨fun h => h.2,fun h => ⟨hw,h⟩⟩
  have hOpen : IsOpen (originalCornerPositiveQuadrant : Set (Y × (ℝ × ℝ))) :=
    (isOpen_lt continuous_const (continuous_fst.comp continuous_snd)).inter
      (isOpen_lt continuous_const (continuous_snd.comp continuous_snd))
  have hPopen : IsOpen P := (a.continuousOn.mono hA).isOpen_inter_preimage hU hOpen
  have hOpen' : IsOpen (originalCornerPositiveQuadrant : Set (Z × (ℝ × ℝ))) :=
    (isOpen_lt continuous_const (continuous_fst.comp continuous_snd)).inter
      (isOpen_lt continuous_const (continuous_snd.comp continuous_snd))
  have hQopen : IsOpen Q := (b.continuousOn.mono hB).isOpen_inter_preimage hU hOpen'
  have hD : Disjoint P Q := disjoint_left.mpr (fun w hw hw' => hDis w hw.1 ⟨hw.2,hw'.2⟩)
  let Pair : OriginalLocalExteriorBranchPair E p := by
    refine ⟨P,Q,U,hU.mem_nhds hp,hPopen,hQopen,hD,
    (fun w hw => (hIs w hw.1).mpr (Or.inl hw.2)),(fun w hw => (hIs w hw.1).mpr (Or.inr hw.2)),?_,?_,?_⟩
    · rintro w ⟨hwE,hwU⟩
      rcases (hIs w hwU).mp hwE with h|h
      · exact Or.inl ⟨hwU,h⟩
      · exact Or.inr ⟨hwU,h⟩
    · exact original_corner_written_quadrant_cofinal_connected_refinements A p (hAS.symm ▸ hp) P hP
    · exact original_corner_written_quadrant_cofinal_connected_refinements B p (hBS.symm ▸ hp) Q hQ

  refine ⟨Pair,?_ ,?_⟩
  · filter_upwards [hU.mem_nhds hp] with w hw
    change (w ∈ U ∧ a w ∈ originalCornerPositiveQuadrant) ↔ _
    exact and_iff_right hw
  · filter_upwards [hU.mem_nhds hp] with w hw
    change (w ∈ U ∧ b w ∈ originalCornerPositiveQuadrant) ↔ _
    exact and_iff_right hw

end
end EMClassification
#print axioms EMClassification.original_local_branch_pair_from_two_actual_quadrant_charts_keeps_sign_germs
