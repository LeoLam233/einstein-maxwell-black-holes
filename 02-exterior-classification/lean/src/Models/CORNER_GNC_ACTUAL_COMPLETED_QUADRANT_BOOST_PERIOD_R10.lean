import TOD2_CORNER_GNC_ACTUAL_COMPLETE_COEFFICIENT_SYNTHETIC_CORNER_R10
import TOD2_CORNER_GNC_ACTUAL_FOUR_BOOST_TRUE_LINEAR_R2

/-! The exact outer quadrant boost extends as a true local tensor
identity in the artificial two-sided normal chart. Zero extension
keeps the same labels and the same finite return on both null axes. -/
namespace EMClassification.WedgeEdge
open Set Filter Function
open scoped ContDiff Topology BigOperators
noncomputable section
set_option autoImplicit false

theorem gnc_actual_quadrant_period_is_exact_four_coordinate_boost
    (κ P:ℝ) (κ0:κ≠0) (z:SpaceTimeModel) (A:0<axisRead 0 z) :
    gncActualLogQuadrant κ (gncActualFourQuadrantBoost (Real.exp (κ*P)) z)=
      gncActualLogQuadrant κ z+P • eAxis 0 := by
  let a:=Real.exp (κ*P)
  obtain ⟨E₀,E₁,E₂,E₃⟩ := gnc_actual_four_quadrant_boost_reads_all_coordinates a z
  obtain ⟨p,r⟩ := gnc_original_period_moves_log_but_not_radial κ P (axisRead 0 z) (axisRead 1 z) κ0 A
  change Real.log (a*axisRead 0 z)/κ=Real.log (axisRead 0 z)/κ+P at p
  change κ*(a*axisRead 0 z)*(axisRead 1 z/a)/2=κ*axisRead 0 z*axisRead 1 z/2 at r
  unfold gncActualLogQuadrant
  rw [E₀,E₁,E₂,E₃,p,r,add_smul]
  abel

theorem gnc_actual_quadrant_smooth_period_core_is_boost_invariant
    (κ a:ℝ) (a0:a≠0) (z:SpaceTimeModel) :
    gncActualMeanSmoothQuadrantCore κ (gncActualFourQuadrantBoost a z)=gncActualMeanSmoothQuadrantCore κ z := by
  obtain ⟨E₀,E₁,E₂,E₃⟩ := gnc_actual_four_quadrant_boost_reads_all_coordinates a z
  unfold gncActualMeanSmoothQuadrantCore
  rw [E₀,E₁,E₂,E₃]
  have E : κ*(a*axisRead 0 z)*(axisRead 1 z/a)/2=κ*axisRead 0 z*axisRead 1 z/2 := by
    field_simp [a0]
  rw [E]

theorem gnc_actual_completed_periodic_coefficient_same_positive_boost
    (κ P:ℝ) (κ0:κ≠0) (O:Set SpaceTimeModel) (f:SpaceTimeModel→ℝ)
    (Per:∀x∈O,f (x+P • eAxis 0)=f x) (z:SpaceTimeModel)
    (room:0<z 0→0<z 1→gncActualLogQuadrant κ z∈O) :
    gncActualCompletedCornerCoefficient κ P f (gncActualFourQuadrantBoost (Real.exp (κ*P)) z)=
      gncActualCompletedCornerCoefficient κ P f z := by
  let a:=Real.exp (κ*P)
  let z':=gncActualFourQuadrantBoost a z
  have a0 : 0<a := Real.exp_pos _
  have C₀ := gnc_actual_quadrant_smooth_period_core_is_boost_invariant κ a a0.ne' z
  obtain ⟨J₀,J₁,_,_⟩ := gnc_actual_four_quadrant_boost_reads_all_coordinates a z
  change z' 0=a*z 0 at J₀
  change z' 1=z 1/a at J₁
  have both : (0<z' 0 ∧ 0<z' 1) ↔ (0<z 0 ∧ 0<z 1) := by
    rw [J₀,J₁]
    constructor
    · rintro ⟨A,B⟩
      constructor
      · by_contra! h
        exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos a0.le h)) A
      · by_contra! h
        exact (not_lt_of_ge (div_nonpos_of_nonpos_of_nonneg h a0.le)) B
    · rintro ⟨A,B⟩
      exact ⟨mul_pos a0 A,div_pos B a0⟩
  change gncActualCompletedCornerCoefficient κ P f z'=_
  unfold gncActualCompletedCornerCoefficient gncActualZeroOutsideOpenQuadrant
  rw [C₀]
  by_cases pos:0<z 0∧0<z 1
  · rw [ite_eq_left (both.mpr pos),ite_eq_left pos]
    simp only [Function.comp_apply]
    have H : gncActualLogQuadrant κ z'=gncActualLogQuadrant κ z+P • eAxis 0 :=
      gnc_actual_quadrant_period_is_exact_four_coordinate_boost κ P κ0 z pos.1
    rw [H,Per _ (room pos.1 pos.2)]
    unfold gncActualMeanOnOriginalTimeZero
    rw [gnc_actual_erase_time_is_invariant_in_stationary_direction]
  · have pos' : ¬ (0<z' 0 ∧ 0<z' 1) := fun H=>pos (both.mp H)
    rw [ite_eq_right pos',ite_eq_right pos]

end
end EMClassification.WedgeEdge
#print axioms EMClassification.WedgeEdge.gnc_actual_quadrant_period_is_exact_four_coordinate_boost
#print axioms EMClassification.WedgeEdge.gnc_actual_completed_periodic_coefficient_same_positive_boost
#print axioms EMClassification.WedgeEdge.gnc_actual_quadrant_smooth_period_core_is_boost_invariant

