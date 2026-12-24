import integration_tod3.StationaryActualErnstPrimitiveBox

/-! The original off-axis seed uses the positively oriented coordinate
q=-cos(theta), not cos(theta). This preserves the exact stationary
flow and avoids conjugating an otherwise self-dual Maxwell field. -/
namespace EMClassification.KNConverse
open Set Function
open EMClassification.Tod3.StationaryTransform EMClassification.Tod3.StationaryPrimitive
open scoped Topology
noncomputable section
set_option autoImplicit false

def actualKNPositiveOrientationBox (root:ℝ) : Set SpaceTimeModel :=
  (axisRead 1 ⁻¹' Ioi root) ∩ (axisRead 2 ⁻¹' Ioo (-1:ℝ) 1)

theorem kn_off_axis_actual_box_open_and_convex (root:ℝ) :
    IsOpen (actualKNPositiveOrientationBox root) ∧ Convex ℝ (actualKNPositiveOrientationBox root) := by
  constructor
  · exact (isOpen_Ioi.preimage (axisRead 1).continuous).inter
      (isOpen_Ioo.preimage (axisRead 2).continuous)
  · exact ((convex_Ioi root).linear_preimage (axisRead 1).toLinearMap).inter
      ((convex_Ioo (-1:ℝ) 1).linear_preimage (axisRead 2).toLinearMap)

theorem kn_off_axis_actual_box_has_time_zero_base (root:ℝ) :
    ∃ y∈actualKNPositiveOrientationBox root,axisRead 0 y=0 := by
  let y : SpaceTimeModel := (root+1) • eAxis 1
  have h (i:Fin 4) : axisRead i y=(root+1)*(if i=1 then 1 else 0) := by
    rw [show y=(root+1) • eAxis 1 from rfl,map_smul,smul_eq_mul]
    simp [axisRead,eAxis]
  refine ⟨y,⟨?_,?_⟩,?_⟩
  · change root<axisRead 1 y
    rw [h]
    simp
  · change -1<axisRead 2 y ∧ axisRead 2 y<1
    rw [h]
    norm_num
  · rw [h]
    norm_num

theorem kn_off_axis_actual_box_project_stationary_time (root:ℝ)
    (y:SpaceTimeModel) (hy:y∈actualKNPositiveOrientationBox root) :
    gaugeTimeProjection (axisRead 0) (eAxis 0) y∈actualKNPositiveOrientationBox root := by
  have stat (i:Fin 4) (hi:i≠0) :
      axisRead i (gaugeTimeProjection (axisRead 0) (eAxis 0) y)=axisRead i y := by
    rw [gaugeTimeProjection_slot,map_sub,map_smul,smul_eq_mul]
    have q : axisRead i (eAxis 0)=0 := by simp [axisRead,eAxis,hi]
    rw [q,mul_zero,sub_zero]
  have h1 := stat 1 (by decide)
  have h2 := stat 2 (by decide)
  change root<axisRead 1 _ ∧ axisRead 2 _∈Ioo (-1:ℝ) 1
  rw [h1,h2]
  exact hy

end
end EMClassification.KNConverse
#print axioms EMClassification.KNConverse.kn_off_axis_actual_box_open_and_convex
#print axioms EMClassification.KNConverse.kn_off_axis_actual_box_has_time_zero_base
#print axioms EMClassification.KNConverse.kn_off_axis_actual_box_project_stationary_time
