import TOD6_OTHER_END_ACTUAL_NATIVE_NORMAL_SPATIAL_EQUIV
import Mathlib.Tactic.Linarith

namespace EMClassification
noncomputable section

/-- The actual corner need not have independent *spatial* inward
normals: they may coincide. They cannot be opposed. The difference of
the actual two spatial null velocities is always a direction into both
strict sides of the marked cut. -/
theorem other_end_actual_distinct_unit_velocities_have_same_inward_direction
    {V : Type*} [AddCommGroup V] [Module ℝ V]
    (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (v w : V)
    (hSym : B v w = B w v) (hV : B v v = 1) (hW : B w w = 1)
    (hNe : v ≠ w) (hPos : ∀ u ≠ 0, 0 < B u u) :
    0 < B (-v) (w-v) ∧ 0 < B w (w-v) := by
  have hD := hPos (w-v) (sub_ne_zero.mpr (Ne.symm hNe))
  simp only [map_sub,LinearMap.sub_apply] at hD
  constructor
  · simp only [map_neg, LinearMap.neg_apply,map_sub,hV]
    linarith
  · rw [map_sub,hW]
    linarith

end
end EMClassification
#print axioms EMClassification.other_end_actual_distinct_unit_velocities_have_same_inward_direction