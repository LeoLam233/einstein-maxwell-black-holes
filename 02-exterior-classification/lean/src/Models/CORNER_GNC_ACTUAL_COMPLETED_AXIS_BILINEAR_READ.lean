import TOD2_CORNER_GNC_ACTUAL_COMPLETED_METRIC_AFFINE_B_RAYS_R3
import TOD2_CORNER_GNC_ACTUAL_COMMON_AXIS_RESCALED_TRANSVERSE_R3

/-! On the actual B=0 axis the completed matrix and the transverse
normal calculation use literally the same angular metric and same
one-half null pairing, on arbitrary physical written vectors. -/
namespace EMClassification.WedgeEdge
open Set Function
open scoped BigOperators
noncomputable section
set_option autoImplicit false
local notation "E" => SpaceTimeModel
local notation "Y" => (Fin 2→ℝ)

def gncActualAxisAngularBilinear (Γ:Fin 2→Fin 2→ℝ) : Y→L[ℝ]Y→L[ℝ]ℝ :=
  ∑ i:Fin 2,∑j:Fin 2,Γ i j •
    (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _:Fin 2=>ℝ) i).smulRight
      (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _:Fin 2=>ℝ) j)

theorem gnc_actual_axis_angular_bilinear_all_slots (Γ:Fin 2→Fin 2→ℝ) (u v:Y) :
    gncActualAxisAngularBilinear Γ u v=∑i:Fin 2,∑j:Fin 2,Γ i j*u i*v j := by
  simp only [gncActualAxisAngularBilinear,sum_apply,smul_apply,ContinuousLinearMap.smulRight_apply,
    smul_eq_mul,ContinuousLinearMap.proj_apply]
  simp only [mul_assoc]

theorem gnc_actual_completed_axis_reads_same_marked_angular_metric
    (κ P:ℝ) (f:E→ℝ) (h:Fin 2→E→ℝ) (γ:Fin 2→Fin 2→E→ℝ)
    (z u v:E) (Z:axisRead 1 z=0) :
    let Γ:=fun i j=>gncActualCompletedCornerCoefficient κ P (γ i j) z
    chartB (gncActualCompletedMetricMatrix κ P f h γ) z u v=
      gncCommonAxisMetric (gncActualAxisAngularBilinear Γ)
        (gncActualCornerReadVelocity u) (gncActualCornerReadVelocity v) := by
  intro Γ
  rw [chartB_eval]
  unfold gncActualCompletedMetricMatrix gncActualCompletedMetricValue gncCommonAxisMetric
  simp [gncQuadrantMetricValue,gncActualCornerReadVelocity,Fin.sum_univ_four,Fin.sum_univ_two,Z,eAxis,
    gnc_actual_axis_angular_bilinear_all_slots,Γ]
  ring

end
end EMClassification.WedgeEdge
#print axioms EMClassification.WedgeEdge.gnc_actual_axis_angular_bilinear_all_slots
#print axioms EMClassification.WedgeEdge.gnc_actual_completed_axis_reads_same_marked_angular_metric
