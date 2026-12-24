import TOD6_OTHER_END_ACTUAL_NATIVE_PLANE_SMOOTH_WRITTEN_R2
namespace EMClassification

/-- The sweep through a genuine nonzero Cartesian plane has codimension one. -/
theorem other_end_actual_sweep_parameter_finrank
    (P : SpaceModel →L[ℝ] ℝ) (hP : P ≠ 0) :
    Module.finrank ℝ ((ℝ × P.ker) × ℝ) = Module.finrank ℝ SpaceTimeModel := by
  have hsurj : Function.Surjective P := by
    have h : ∃ x, P x ≠ 0 := by
      by_contra! hh
      apply hP
      ext x
      exact hh x
    obtain ⟨x,hx⟩ := h
    intro y
    refine ⟨(y / P x) • x,?_⟩
    rw [map_smul,smul_eq_mul,div_mul_cancel₀ _ hx]
  have hr : LinearMap.range P.toLinearMap = ⊤ := LinearMap.range_eq_top.mpr hsurj
  have hk := P.toLinearMap.finrank_range_add_finrank_ker
  rw [hr,finrank_top,Module.finrank_self] at hk
  have h3 : Module.finrank ℝ SpaceModel = 3 := by simp [SpaceModel]
  have h4 : Module.finrank ℝ SpaceTimeModel = 4 := by simp [SpaceTimeModel]
  change 1 + Module.finrank ℝ P.ker = _ at hk
  rw [h3] at hk
  rw [Module.finrank_prod,Module.finrank_prod,Module.finrank_self,h4]
  omega

end EMClassification
#print axioms EMClassification.other_end_actual_sweep_parameter_finrank
