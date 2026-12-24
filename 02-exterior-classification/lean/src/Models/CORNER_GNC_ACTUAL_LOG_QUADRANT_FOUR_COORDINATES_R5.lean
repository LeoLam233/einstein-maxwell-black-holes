import TOD2_CORNER_GNC_ACTUAL_LOG_EULER_CHAIN_R3
import TOD2_CORNER_GNC_ACTUAL_TANGENTIAL_SHEET_FILTRATION_R2

/-! The literal four-coordinate logarithmic map for the
physically completed corner. The two unchanged labels are kept
through the derivative, along with both normal coefficients. -/
namespace EMClassification.WedgeEdge
open Set Filter Function
open EMClassification.Tod3.StationaryRicci
open scoped ContDiff Topology BigOperators
noncomputable section
set_option autoImplicit false

def gncActualLogQuadrant (κ:ℝ) (z:SpaceTimeModel) : SpaceTimeModel :=
  (Real.log (axisRead 0 z)/κ) • eAxis 0+
  (κ*axisRead 0 z*axisRead 1 z/2) • eAxis 1+
  (axisRead 2 z) • eAxis 2+(axisRead 3 z) • eAxis 3

theorem gnc_actual_log_quadrant_true_radial_slot (κ:ℝ) (z:SpaceTimeModel) :
    axisRead 1 (gncActualLogQuadrant κ z)=κ*axisRead 0 z*axisRead 1 z/2 := by
  simp [gncActualLogQuadrant,axisRead,eAxis]

theorem gnc_actual_log_quadrant_smoothAt (κ:ℝ) (z:SpaceTimeModel) (A:0<axisRead 0 z) :
    ContDiffAt ℝ ∞ (gncActualLogQuadrant κ) z := by
  unfold gncActualLogQuadrant
  have C (i:Ix4) : ContDiffAt ℝ ∞ (axisRead i) z := (axisRead i).contDiff.contDiffAt
  have L := (C 0).log A.ne'
  exact ((((L.div_const κ).smul contDiffAt_const).add
    ((((contDiffAt_const.mul (C 0)).mul (C 1)).div_const 2).smul contDiffAt_const)).add
      ((C 2).smul contDiffAt_const)).add ((C 3).smul contDiffAt_const)

theorem gnc_actual_log_quadrant_direction_derivative
    (κ:ℝ) (κ0:κ≠0) (z w:SpaceTimeModel) (A:0<axisRead 0 z) :
    HasDerivAt (fun t:ℝ=>gncActualLogQuadrant κ (z+t • w))
      ((axisRead 0 w/(κ*axisRead 0 z)) • eAxis 0+
        (κ/2*(axisRead 1 z*axisRead 0 w+axisRead 0 z*axisRead 1 w)) • eAxis 1+
        (axisRead 2 w) • eAxis 2+(axisRead 3 w) • eAxis 3) 0 := by
  obtain ⟨v,r⟩ := gnc_actual_quadrant_v_r_velocity κ (axisRead 0 z) (axisRead 1 z)
    (axisRead 0 w) (axisRead 1 w) κ0 A
  have S (i:Ix4) : HasDerivAt (fun t:ℝ=>axisRead i z+t*axisRead i w) (axisRead i w) 0 := by
    simpa only [one_mul,id_eq] using ((hasDerivAt_id (0:ℝ)).mul_const (axisRead i w)).const_add (axisRead i z)
  have E (i:Ix4) (t:ℝ): axisRead i (z+t • w)=axisRead i z+t*axisRead i w := by
    rw [map_add,map_smul,smul_eq_mul]
  have Q := (((v.smul_const (eAxis 0)).add
    (r.smul_const (eAxis 1))).add ((S 2).smul_const (eAxis 2))).add ((S 3).smul_const (eAxis 3))
  apply Q.congr_of_eventuallyEq
  filter_upwards [] with t
  rw [gncActualLogQuadrant,E,E,E,E]
  rfl

theorem gnc_actual_log_quadrant_physical_euler_words
    (f:SpaceTimeModel→ℝ) (κ:ℝ) (κ0:κ≠0) (z:SpaceTimeModel)
    (A:0<axisRead 0 z)
    (D:DifferentiableAt ℝ f (gncActualLogQuadrant κ z)) :
    let y:=gncActualLogQuadrant κ z
    let u:=fun x=>f (gncActualLogQuadrant κ x)
    axisRead 0 z*chartPartial u z 0=κ⁻¹*chartPartial f y 0+axisRead 1 y*chartPartial f y 1 ∧
    axisRead 1 z*chartPartial u z 1=axisRead 1 y*chartPartial f y 1 ∧
    chartPartial u z 2=chartPartial f y 2 ∧ chartPartial u z 3=chartPartial f y 3 := by
  intro y u
  have F : DifferentiableAt ℝ u z :=
    D.comp z ((gnc_actual_log_quadrant_smoothAt κ z A).differentiableAt (by simp))
  have C (i:Ix4) :
      chartPartial u z i=
      fderiv ℝ f y
        ((axisRead 0 (eAxis i)/(κ*axisRead 0 z)) • eAxis 0+
        (κ/2*(axisRead 1 z*axisRead 0 (eAxis i)+axisRead 0 z*axisRead 1 (eAxis i))) • eAxis 1+
        (axisRead 2 (eAxis i)) • eAxis 2+(axisRead 3 (eAxis i)) • eAxis 3) := by
    have M := gnc_actual_log_quadrant_direction_derivative κ κ0 z (eAxis i) A
    have Z0 : z+(0:ℝ) • eAxis i=z := by simp
    have J0 : gncActualLogQuadrant κ (z+(0:ℝ) • eAxis i)=y := congrArg (gncActualLogQuadrant κ) Z0
    have L : DifferentiableAt ℝ f (gncActualLogQuadrant κ (z+(0:ℝ) • eAxis i)) := by rw [J0]; exact D
    have V := L.hasFDerivAt.comp_hasDerivAt 0 M
    have hc : HasDerivAt (fun t:ℝ=>z+t • eAxis i) (eAxis i) 0 := by
      simpa only [one_smul,id_eq] using ((hasDerivAt_id (0:ℝ)).smul_const (eAxis i)).const_add z
    have E := F.hasFDerivAt.comp_hasDerivAt_of_eq (0:ℝ) hc Z0.symm
    change HasDerivAt (fun t:ℝ=>u (z+t • eAxis i)) (chartPartial u z i) 0 at E
    rw [J0] at V
    exact E.unique V
  have R : axisRead 1 y=κ*axisRead 0 z*axisRead 1 z/2 := gnc_actual_log_quadrant_true_radial_slot κ z
  have av (i j:Ix4) : axisRead i (eAxis j)=if i=j then 1 else 0 := rfl
  rw [C 0,C 1,C 2,C 3,R]
  norm_num [av,map_add,map_smul,smul_eq_mul]
  unfold chartPartial
  refine ⟨?_,?_,rfl,rfl⟩
  · field_simp [κ0,A.ne']
  · ring

end
end EMClassification.WedgeEdge
#print axioms EMClassification.WedgeEdge.gnc_actual_log_quadrant_direction_derivative
#print axioms EMClassification.WedgeEdge.gnc_actual_log_quadrant_physical_euler_words

