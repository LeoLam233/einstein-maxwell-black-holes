import NULL_AREA_PARTIAL_COMPACT_R2

open Set Filter Function MeasureTheory
open scoped Topology
namespace EMClassification
noncomputable section

/-- Choose finite artificial faces strictly outside the compact
support of a weighted component, with its weakly integrated
derivative vanishing there as well. -/
theorem nullArea_compact_faces {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (π : E → ℝ) (hπ : Continuous π) {W : E → ℝ}
    (hW : HasCompactSupport W) :
    ∃ a c : ℝ, a < c ∧ ∀ x, π x ∉ Ioo a c →
      W x = 0 ∧ ∀ v, fderiv ℝ W x v = 0 := by
  have hK : IsCompact (π '' tsupport W) := hW.image hπ
  obtain ⟨B,hB⟩ := hK.exists_bound_of_continuousOn continuous_id.continuousOn
  let a := -(max 0 B+1)
  let c := max 0 B+1
  have hc : 0 < c := by dsimp [c]; positivity
  refine ⟨a,c,neg_lt_self hc,?_⟩
  intro x hx
  have hs : x ∉ tsupport W := by
    intro hk
    have hb : |π x| ≤ max 0 B :=
      (show ‖π x‖ ≤ B from hB _ (mem_image_of_mem π hk)).trans (le_max_right _ _)
    exact hx ⟨by dsimp [a]; linarith [(abs_le.mp hb).1],
      by dsimp [c]; linarith [(abs_le.mp hb).2]⟩
  have h := notMem_tsupport_iff_eventuallyEq.mp hs
  refine ⟨h.eq_of_nhds,fun v => ?_⟩
  have hd : fderiv ℝ W x = 0 :=
    ((hasFDerivAt_const (0:ℝ) x).congr_of_eventuallyEq h).fderiv
  rw [hd,zero_apply]

end
end EMClassification
#print axioms EMClassification.nullArea_compact_faces
