import TOD2_CORNER_GNC_ACTUAL_LOG_QUADRANT_FOUR_COORDINATES_R5
import TOD2_CORNER_GNC_ARTIFICIAL_EXACT_PERIOD_ACTION_R2

/-! The actual linear normal-coordinate period map, including its
physical derivative and the entire fixed transverse axis. -/
namespace EMClassification.WedgeEdge
open Set Filter Function
open scoped ContDiff Topology BigOperators
noncomputable section
set_option autoImplicit false

def gncActualFourQuadrantBoost (a:ℝ) (z:SpaceTimeModel) : SpaceTimeModel :=
  (a*axisRead 0 z) • eAxis 0+(axisRead 1 z/a) • eAxis 1+
    axisRead 2 z • eAxis 2+axisRead 3 z • eAxis 3

theorem gnc_actual_four_quadrant_boost_reads_all_coordinates (a:ℝ) (z:SpaceTimeModel) :
    let B:=gncActualFourQuadrantBoost a z
    axisRead 0 B=a*axisRead 0 z ∧ axisRead 1 B=axisRead 1 z/a ∧
      axisRead 2 B=axisRead 2 z ∧ axisRead 3 B=axisRead 3 z := by
  simp [gncActualFourQuadrantBoost,axisRead,eAxis]


def gncActualFourQuadrantBoostCL (a:ℝ) : SpaceTimeModel→L[ℝ]SpaceTimeModel :=
  a • (axisRead 0).smulRight (eAxis 0)+a⁻¹ • (axisRead 1).smulRight (eAxis 1)+
    (axisRead 2).smulRight (eAxis 2)+(axisRead 3).smulRight (eAxis 3)

theorem gnc_actual_four_quadrant_boost_is_same_linear_map (a:ℝ) (z:SpaceTimeModel) :
    gncActualFourQuadrantBoostCL a z=gncActualFourQuadrantBoost a z := by
  unfold gncActualFourQuadrantBoostCL gncActualFourQuadrantBoost
  simp only [_root_.add_apply,_root_.smul_apply,ContinuousLinearMap.smulRight_apply]
  have E : a⁻¹*axisRead 1 z=axisRead 1 z/a := by
    rw [div_eq_mul_inv,mul_comm]
  rw [smul_smul,smul_smul,E]

theorem gnc_actual_four_quadrant_boost_has_true_fderiv (a:ℝ) (z:SpaceTimeModel) :
    HasFDerivAt (gncActualFourQuadrantBoost a) (gncActualFourQuadrantBoostCL a) z :=
  (gncActualFourQuadrantBoostCL a).hasFDerivAt.congr_of_eventuallyEq
    (Filter.Eventually.of_forall (fun z=>(gnc_actual_four_quadrant_boost_is_same_linear_map a z).symm))

theorem gnc_actual_four_quadrant_boost_fixes_whole_label_axis
    (a:ℝ) (z:SpaceTimeModel) (A0:z 0=0) (B0:z 1=0) :
    gncActualFourQuadrantBoost a z=z := by
  obtain ⟨J₀,J₁,J₂,J₃⟩ := gnc_actual_four_quadrant_boost_reads_all_coordinates a z
  apply PiLp.ext
  intro i
  fin_cases i
  · change axisRead 0 (gncActualFourQuadrantBoost a z)=z 0
    rw [J₀,show axisRead 0 z=z 0 from rfl,A0,mul_zero]
  · change axisRead 1 (gncActualFourQuadrantBoost a z)=z 1
    rw [J₁,show axisRead 1 z=z 1 from rfl,B0,zero_div]
  · exact J₂
  · exact J₃

theorem gnc_actual_four_quadrant_boost_true_derivative_normal_eigenvalues
    (a:ℝ) (z:SpaceTimeModel) :
    let D:=fderiv ℝ (gncActualFourQuadrantBoost a) z
    D (eAxis 0)=a • eAxis 0 ∧ D (eAxis 1)=a⁻¹ • eAxis 1 ∧
      D (eAxis 2)=eAxis 2 ∧ D (eAxis 3)=eAxis 3 := by
  rw [(gnc_actual_four_quadrant_boost_has_true_fderiv a z).fderiv]
  simp [gncActualFourQuadrantBoostCL,axisRead,eAxis]

end
end EMClassification.WedgeEdge
#print axioms EMClassification.WedgeEdge.gnc_actual_four_quadrant_boost_reads_all_coordinates
#print axioms EMClassification.WedgeEdge.gnc_actual_four_quadrant_boost_has_true_fderiv
#print axioms EMClassification.WedgeEdge.gnc_actual_four_quadrant_boost_fixes_whole_label_axis
#print axioms EMClassification.WedgeEdge.gnc_actual_four_quadrant_boost_true_derivative_normal_eigenvalues

