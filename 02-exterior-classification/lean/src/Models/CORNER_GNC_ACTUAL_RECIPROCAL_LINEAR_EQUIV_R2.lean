import TOD2_CORNER_GNC_ACTUAL_FOUR_BOOST_TRUE_LINEAR_R2

/-! The reciprocal positive normal scaling is a true linear equivalence
in the very same completed four-axis writing. The two screen coordinates
are fixed, including at the artificial vertex. -/
namespace EMClassification.WedgeEdge
open Set Function
open scoped ContDiff
noncomputable section
set_option autoImplicit false

theorem gnc_actual_four_quadrant_boost_reciprocal_inverse
    (a:ℝ) (a0:a≠0) (x:SpaceTimeModel) :
    gncActualFourQuadrantBoost a⁻¹ (gncActualFourQuadrantBoost a x)=x := by
  let u:=gncActualFourQuadrantBoost a x
  obtain ⟨L0,L1,L2,L3⟩:=gnc_actual_four_quadrant_boost_reads_all_coordinates a x
  obtain ⟨R0,R1,R2,R3⟩:=gnc_actual_four_quadrant_boost_reads_all_coordinates a⁻¹ u
  apply PiLp.ext
  intro i
  fin_cases i
  · change axisRead 0 (gncActualFourQuadrantBoost a⁻¹ u)=axisRead 0 x
    rw [R0,show axisRead 0 u=a*axisRead 0 x from L0,←mul_assoc,inv_mul_cancel₀ a0,one_mul]
  · change axisRead 1 (gncActualFourQuadrantBoost a⁻¹ u)=axisRead 1 x
    rw [R1,show axisRead 1 u=axisRead 1 x/a from L1,div_inv_eq_mul,div_mul_cancel₀ _ a0]
  · exact R2.trans L2
  · exact R3.trans L3

def gncActualFourQuadrantBoostEquiv (a:ℝ) (a0:a≠0) : SpaceTimeModel≃L[ℝ]SpaceTimeModel where
  toLinearEquiv :=
    { (gncActualFourQuadrantBoostCL a).toLinearMap with
      invFun := gncActualFourQuadrantBoostCL a⁻¹
      left_inv := by
        intro x
        change gncActualFourQuadrantBoostCL a⁻¹ (gncActualFourQuadrantBoostCL a x)=x
        rw [gnc_actual_four_quadrant_boost_is_same_linear_map,gnc_actual_four_quadrant_boost_is_same_linear_map]
        exact gnc_actual_four_quadrant_boost_reciprocal_inverse a a0 x
      right_inv := by
        intro x
        change gncActualFourQuadrantBoostCL a (gncActualFourQuadrantBoostCL a⁻¹ x)=x
        rw [gnc_actual_four_quadrant_boost_is_same_linear_map,gnc_actual_four_quadrant_boost_is_same_linear_map]
        simpa only [inv_inv] using gnc_actual_four_quadrant_boost_reciprocal_inverse a⁻¹ (inv_ne_zero a0) x }
  continuous_toFun := (gncActualFourQuadrantBoostCL a).continuous
  continuous_invFun := (gncActualFourQuadrantBoostCL a⁻¹).continuous

theorem gnc_actual_four_quadrant_boost_equiv_reads_same_map (a:ℝ) (a0:a≠0) :
    (gncActualFourQuadrantBoostEquiv a a0).toContinuousLinearMap=gncActualFourQuadrantBoostCL a := by
  ext x : 1
  rfl

end
end EMClassification.WedgeEdge
#print axioms EMClassification.WedgeEdge.gnc_actual_four_quadrant_boost_reciprocal_inverse
#print axioms EMClassification.WedgeEdge.gnc_actual_four_quadrant_boost_equiv_reads_same_map
