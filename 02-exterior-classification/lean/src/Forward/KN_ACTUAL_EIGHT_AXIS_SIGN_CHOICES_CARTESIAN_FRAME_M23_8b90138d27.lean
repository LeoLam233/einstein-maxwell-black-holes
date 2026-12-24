import integration_tod3.RecoveryActualSameOriginalADMOrbitMetricNormalizesDevelopment

/-! Eight signed-coordinate charts suffice for an arbitrary orthogonal
frame. The mean of det(I + D A) over all diagonal signs D is one, for
every real 3x3 A. The root cannot lose a hidden antipodal direction
when the spatial sphere is joined by straight segments. -/
namespace EMClassification.Tod3.Recovery
open Set Filter Function SpinClifford
open scoped Topology Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

def knActualThreeCartesianSigns (a b c:ℝ):SpinRealMatrix:=Matrix.diagonal ![a,b,c]

theorem kn_actual_all_eight_sign_choices_have_constant_total_cartesian_determinant (J:SpinRealMatrix):
    let d:=fun a b c=>((1:SpinRealMatrix)+knActualThreeCartesianSigns a b c*J).det
    d 1 1 1+d 1 1 (-1)+d 1 (-1) 1+d 1 (-1) (-1)+d (-1) 1 1+d (-1) 1 (-1)+d (-1) (-1) 1+d (-1) (-1) (-1)=8 := by
  intro d
  simp [d,knActualThreeCartesianSigns,Matrix.det_fin_three,Matrix.add_apply,Matrix.diagonal_mul]
  ring

theorem kn_actual_every_cartesian_frame_has_a_signed_axis_choice_without_any_antipodal_direction
    (J:SpinRealMatrix) :
    ∃a b c:ℝ,(a=1∨a= -1) ∧ (b=1∨b= -1) ∧ (c=1∨c= -1) ∧
      IsUnit ((1:SpinRealMatrix)+knActualThreeCartesianSigns a b c*J).det := by
  let d:=fun a b c:ℝ=>((1:SpinRealMatrix)+knActualThreeCartesianSigns a b c*J).det
  by_contra bad
  have vanish (a b c:ℝ) (ha:a=1∨a= -1) (hb:b=1∨b= -1) (hc:c=1∨c= -1):d a b c=0:=by
    by_contra ne
    exact bad ⟨a,b,c,ha,hb,hc,isUnit_iff_ne_zero.mpr ne⟩
  have e:=kn_actual_all_eight_sign_choices_have_constant_total_cartesian_determinant J
  change d 1 1 1+d 1 1 (-1)+d 1 (-1) 1+d 1 (-1) (-1)+d (-1) 1 1+d (-1) 1 (-1)+d (-1) (-1) 1+d (-1) (-1) (-1)=8 at e
  have pos:(1:ℝ)=1∨(1:ℝ)= -1:=Or.inl rfl
  have neg:(-1:ℝ)=1∨(-1:ℝ)= -1:=Or.inr rfl
  rw [vanish _ _ _ pos pos pos,vanish _ _ _ pos pos neg,vanish _ _ _ pos neg pos,vanish _ _ _ pos neg neg,
    vanish _ _ _ neg pos pos,vanish _ _ _ neg pos neg,vanish _ _ _ neg neg pos,vanish _ _ _ neg neg neg] at e
  norm_num at e

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_all_eight_sign_choices_have_constant_total_cartesian_determinant
#print axioms EMClassification.Tod3.Recovery.kn_actual_every_cartesian_frame_has_a_signed_axis_choice_without_any_antipodal_direction
