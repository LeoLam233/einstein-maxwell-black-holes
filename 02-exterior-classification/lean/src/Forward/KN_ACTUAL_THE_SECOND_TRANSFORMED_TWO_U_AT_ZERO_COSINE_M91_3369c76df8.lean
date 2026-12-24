import integration_tod3.RecoveryActualSZeroStationaryInverse
namespace EMClassification.Tod3.Recovery
open StationaryTransform StationaryRicci KNConverse
noncomputable section
set_option autoImplicit false

theorem kn_actual_the_literal_second_registered_complex_field_at_the_horizontal_parameter_is_one_true_rank_pull_of_the_unrotated_gravitational_two_form_with_the_unique_Ernst_coefficient
    (U:SpaceTimeModel→ℂ) (Hc:SpaceTimeModel→Two) (w:ℝ→SpaceTimeModel→V4) (y:SpaceTimeModel) (un:U y≠0):
    let t:=Real.pi/2
    let J:=actualRankA stationTime (w t y) (registeredAngleD U t y)
    registeredAngleSecond U Hc w t y=scaleForm (-(star (U y)/(2*U y))) (realFrameComplexPull J (Hc y)):=by
  intro t J
  let u:=U y
  have χ:chiAngle u t=u:=kn_sZero_actual_angle_uses_U u
  have c:cosAngle t=0:=by simp [t,cosAngle]
  have s:sinAngle t=1:=by simp [t,sinAngle]
  have d:denominator u 0=u:=by simp [denominator]
  have z:writtenAngleZSecond u (Hc y) t=scaleForm (-(1/(2*u))) (Hc y):=by
    funext i j
    unfold writtenAngleZSecond
    rw [c,s,exact_auxiliary_secondZ u 0 1 _ (d.symm ▸ un),d]
    unfold scaleForm;ring
  change scaleForm (star (chiAngle u t)) (realFrameComplexPull J (writtenAngleZSecond u (Hc y) t))=_
  rw [χ,z]
  change scaleForm (star u) (pullActualTwo _ (scaleForm _ (Hc y)))=_
  rw [actual_pullConstant_scale]
  funext i j
  unfold scaleForm
  ring

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_the_literal_second_registered_complex_field_at_the_horizontal_parameter_is_one_true_rank_pull_of_the_unrotated_gravitational_two_form_with_the_unique_Ernst_coefficient
