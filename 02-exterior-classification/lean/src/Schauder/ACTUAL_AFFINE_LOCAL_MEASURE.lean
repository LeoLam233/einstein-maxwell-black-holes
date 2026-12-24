import TOD4_SCHAUDER_ACTUAL_AFFINE_WEAK_PULL_R2

/-! The same affine chart preserves membership in the exact
local H² measure class for each physical slot. The actual
finite Haar factor is not discarded before restricting. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Metric TopologicalSpace
open scoped Topology BigOperators ContDiff ENNReal
noncomputable section

theorem actualGraph_affine_restricted_native_volume
    (z : SpaceModel) (E : SpaceModel≃L[ℝ]SpaceModel)
    (Ω : Set SpaceModel) (hΩ : MeasurableSet Ω) :
    let a := actualGraphSchauderAffine z E
    ((volume : Measure SpaceModel).restrict (a⁻¹' Ω)).map a=
      actualGraphSchauderAffineWeight E • ((volume : Measure SpaceModel).restrict Ω) := by
  intro a
  let μ := (volume : Measure SpaceModel)
  have m := a.continuous.measurable
  ext s hs
  rw [Measure.map_apply m hs,Measure.restrict_apply (m hs),←Set.preimage_inter,
    ←Measure.map_apply m (hs.inter hΩ)]
  change ((μ.map a) (s∩Ω))=_
  rw [actualGraph_affine_exact_native_volume]
  rw [Measure.smul_apply,Measure.smul_apply,Measure.restrict_apply hs]

theorem actualGraph_affine_restricted_memLp
    (z : SpaceModel) (E : SpaceModel≃L[ℝ]SpaceModel)
    (Ω : Set SpaceModel) (hΩ : MeasurableSet Ω)
    (f : SpaceModel→ℝ) (p : ℝ≥0∞)
    (h : MemLp f p ((volume : Measure SpaceModel).restrict Ω)) :
    let a := actualGraphSchauderAffine z E
    MemLp (f∘a) p ((volume : Measure SpaceModel).restrict (a⁻¹' Ω)) := by
  intro a
  apply (a.measurableEmbedding.memLp_map_measure_iff).mp
  rw [actualGraph_affine_restricted_native_volume z E Ω hΩ]
  exact h.smul_measure (by unfold actualGraphSchauderAffineWeight; exact ENNReal.ofReal_ne_top)

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGraph_affine_restricted_native_volume
#print axioms EMClassification.Tod4.actualGraph_affine_restricted_memLp
