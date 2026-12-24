import TOD4_GRAPH_FACE_ACTUAL_SINGLE_AXIS_ZERO_WORDS_R2

/-! Successive real smooth zero extension in the same two null
coordinates. At either face (including their intersection) every
true word is zero, not merely the scalar function. -/
namespace EMClassification.WedgeEdge
open Set Filter Function TopologicalSpace Tod4
open scoped ContDiff Topology BigOperators
noncomputable section
set_option autoImplicit false

def gncActualZeroOutsideOpenQuadrant (u:SpaceTimeModel→ℝ) : SpaceTimeModel→ℝ :=
  fun x=>if 0<x 0∧0<x 1 then u x else 0

set_option maxHeartbeats 1600000 in
theorem gnc_actual_double_axis_zero_extension_and_all_word_readout
    (O:Opens SpaceTimeModel) (u:SpaceTimeModel→ℝ)
    (S:ContDiffOn ℝ ∞ u ((O ⊓ actualFaceSinglePositive 1) ⊓ actualFaceSinglePositive 0 : Opens SpaceTimeModel))
    (Q:∀I:List Ix4,∃ C≥0,∀y∈O,0<y 0→0<y 1→
      |actualFaceAxisWord actualFaceAmbientAxis I u y|≤C*(y 0)^2 ∧
      |actualFaceAxisWord actualFaceAmbientAxis I u y|≤C*(y 1)^2) :
    ContDiffOn ℝ ∞ (gncActualZeroOutsideOpenQuadrant u) O ∧
      ∀ I:List Ix4,EqOn (actualFaceAxisWord actualFaceAmbientAxis I (gncActualZeroOutsideOpenQuadrant u))
        (gncActualZeroOutsideOpenQuadrant (actualFaceAxisWord actualFaceAmbientAxis I u)) O := by
  let O₁:=O ⊓ actualFaceSinglePositive 1
  let u₀:=actualFaceSingleZeroExtension 0 u
  have QA : ∀ p∈O₁,p 0=0→∀I:List Ix4,∃ C≥0,
      ∀ᶠ y in 𝓝 p,0<y 0→ |actualFaceAxisWord actualFaceAmbientAxis I u y|≤C*(y 0)^2 := by
    intro p P _ I
    obtain ⟨C,C0,G⟩ := Q I
    refine ⟨C,C0,?_⟩
    filter_upwards [O₁.isOpen.mem_nhds P] with y Y A
    exact (G y Y.1 A Y.2).1
  have SA := actualFace_same_single_zero_extension_is_smooth 0 u O₁ S QA
  have RA := actualFace_same_single_zero_extension_reads_words 0 u O₁ S QA
  have QB : ∀ p∈O,p 1=0→∀I:List Ix4,∃ C≥0,
      ∀ᶠ y in 𝓝 p,0<y 1→ |actualFaceAxisWord actualFaceAmbientAxis I u₀ y|≤C*(y 1)^2 := by
    intro p P _ I
    obtain ⟨C,C0,G⟩ := Q I
    refine ⟨C,C0,?_⟩
    filter_upwards [O.isOpen.mem_nhds P] with y Y B
    have a := RA I (show y∈O₁ from ⟨Y,B⟩)
    change actualFaceAxisWord actualFaceAmbientAxis I u₀ y=
      actualFaceSingleZeroExtension 0 (actualFaceAxisWord actualFaceAmbientAxis I u) y at a
    rw [a]
    by_cases A:0<y 0
    · rw [actualFaceSingleZeroExtension,ite_eq_left A]
      exact (G y Y A B).2
    · rw [actualFaceSingleZeroExtension,ite_eq_right A,abs_zero]
      exact mul_nonneg C0 (sq_nonneg (y 1))
  have SB := actualFace_same_single_zero_extension_is_smooth 1 u₀ O SA QB
  have RB := actualFace_same_single_zero_extension_reads_words 1 u₀ O SA QB
  have E : actualFaceSingleZeroExtension 1 u₀=gncActualZeroOutsideOpenQuadrant u := by
    funext y
    by_cases A:0<y 0 <;> by_cases B:0<y 1 <;> simp [u₀,actualFaceSingleZeroExtension,
      gncActualZeroOutsideOpenQuadrant,A,B]
  refine ⟨E ▸ SB,?_⟩
  intro I y Y
  have R := RB I Y
  rw [E] at R
  by_cases B:0<y 1
  · have H := RA I (show y∈O₁ from ⟨Y,B⟩)
    rw [actualFaceSingleZeroExtension,ite_eq_left B] at R
    rw [R,H]
    simp only [gncActualZeroOutsideOpenQuadrant,B,and_true,actualFaceSingleZeroExtension]
  · rw [R]
    simp [actualFaceSingleZeroExtension,gncActualZeroOutsideOpenQuadrant,B]

end
end EMClassification.WedgeEdge
#print axioms EMClassification.WedgeEdge.gnc_actual_double_axis_zero_extension_and_all_word_readout
