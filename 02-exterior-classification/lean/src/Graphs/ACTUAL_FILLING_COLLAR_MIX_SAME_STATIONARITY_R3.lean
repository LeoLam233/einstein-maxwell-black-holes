import TOD4_GRAPH_ACTUAL_FILLING_ADM_COLLAR_INTERPOLATION_R2

/-! Actual collar cutoff on a common radius commutes with the
combined stationary action, even when its time translations
and angular flow separately do not preserve the original field.
Both local metrics are compared by the same physical tangent map. -/
namespace EMClassification.Tod4
open Set Filter Function ContinuousLinearMap
open scoped Topology
noncomputable section
variable {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E']

theorem actualFilling_ADM_same_stationary_action_preserves_mixed_collar
    (J : E→L[ℝ]E') (a b s : ℝ)
    (H K : E→L[ℝ]E→L[ℝ]ℝ) (H' K' : E'→L[ℝ]E'→L[ℝ]ℝ)
    (Z W : E) (Z' W' : E')
    (h : ∀ x y,H' (J x) (J y)=H x y) (k : ∀ x y,K' (J x) (J y)=K x y)
    (z : J Z=Z') (w : J W=W') (U V : ℝ×E) :
    actualFillingMixMetric a b H' K' Z' W' s (U.1,J U.2) (V.1,J V.2)=
      actualFillingMixMetric a b H K Z W s U V := by
  have Zm : J (actualFillingMixShift Z W s)=actualFillingMixShift Z' W' s := by
    rw [actualFillingMixShift,actualFillingMixShift,map_add,map_smul,map_smul,z,w]
  have M (x y : E) : actualFillingMixSpatial H' K' s (J x) (J y)=actualFillingMixSpatial H K s x y := by
    simp only [actualFillingMixSpatial,add_apply,smul_apply,smul_eq_mul,h,k]
  unfold actualFillingMixMetric filledADMShiftPair
  rw [←Zm,←map_smul,←map_smul,←map_add,←map_add,M]

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualFilling_ADM_same_stationary_action_preserves_mixed_collar