import TOD2_FORWARD_KN_ACTUAL_THE_SECOND_TRANSFORMED_COMPLEX_FIELD_IS_A_SINGLE_UNSCALED_RANK_PULL_OF_THE_ORIGINAL_CORRECTED_KILLING_FORM_WITH_PHASE_MINUS_CONJUGATE_U_OVER_TWO_U_AT_ZERO_COSINE_M91
import integration_tod3.StationaryActualShiftedKillingField
namespace EMClassification.Tod3.Recovery
open StationaryTransform StationaryRicci KNConverse
noncomputable section
set_option autoImplicit false

theorem kn_actual_each_pair_of_native_horizontal_fields_recovers_the_unshifted_phased_Faraday_pull_by_adding_its_true_untransformed_complex_potential_times_the_second_field_before_any_rigidity
    (U Φ:SpaceTimeModel→ℂ) (F H:SpaceTimeModel→Two) (w:ℝ→SpaceTimeModel→V4) (y:SpaceTimeModel) (un:U y≠0):
    let t:=Real.pi/2
    let A:=actualRankA stationTime (w t y) (registeredAngleD U t y)
    registeredAngleFirst U Φ F H w t y=addForms (scaleForm (star (U y)) (realFrameComplexPull A (F y)))
      (scaleForm (-(Φ y)) (registeredAngleSecond U H w t y)):=by
  intro t A
  let u:=U y
  let v:=Φ y
  let h:=H y
  let P:=writtenAngleZSecond u h t
  have co:cosAngle t=0:=by simp [t,cosAngle]
  have si:sinAngle t=1:=by simp [t,sinAngle]
  have d:denominator u 0=u:=by simp [denominator]
  have id(i j:Ix4):gAngle u (h i j) t=P i j:=by
    change gAngle u (h i j) t=secondZ u (cosAngle t) (sinAngle t) (h i j)
    unfold gAngle rotatedG
    rw [co,si,exact_auxiliary_secondZ u 0 1 _ (d.symm ▸ un),d]
    ring
  have pieces:writtenAngleZFirst u v (F y) h t=addForms (F y) (scaleForm (-v) P):=by
    funext i j
    change F y i j-v*gAngle u (h i j) t=F y i j+ -v*P i j
    rw [id];ring
  change scaleForm (star (chiAngle u t)) (realFrameComplexPull A (writtenAngleZFirst u v (F y) h t))=
    addForms (scaleForm (star u) (realFrameComplexPull A (F y)))
      (scaleForm (-v) (scaleForm (star (chiAngle u t)) (realFrameComplexPull A P)))
  rw [kn_sZero_actual_angle_uses_U,pieces]
  unfold realFrameComplexPull
  rw [actual_pullConstant_add,actual_pullConstant_scale]
  funext i j
  unfold addForms scaleForm;ring
end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_each_pair_of_native_horizontal_fields_recovers_the_unshifted_phased_Faraday_pull_by_adding_its_true_untransformed_complex_potential_times_the_second_field_before_any_rigidity
