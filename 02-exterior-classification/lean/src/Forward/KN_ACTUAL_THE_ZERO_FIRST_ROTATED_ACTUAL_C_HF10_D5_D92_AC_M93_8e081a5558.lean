import integration_tod3.RecoveryActualSZeroStationaryInverse
namespace EMClassification.Tod3.Recovery
open StationaryTransform StationaryRicci KNConverse
open scoped BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

theorem kn_actual_the_full_original_complex_Maxwell_form_is_the_signed_physical_charge_multiple_of_the_same_corrected_Killing_form_from_the_vanishing_first_field_pointwise_at_every_nonzero_Ernst_denominator
    (U Φ:SpaceTimeModel→ℂ) (F Hc:SpaceTimeModel→Two) (w:ℝ→SpaceTimeModel→V4) (x:SpaceTimeModel) (β:ℂ)
    (un:U x≠0) (ph:Φ x=β*U x) (wr:(∑i,stationTime i*w (Real.pi/2) x i)=1-registeredAngleD U (Real.pi/2) x)
    (erase:registeredAngleFirst U Φ F Hc w (Real.pi/2) x=0):F x=scaleForm (-(β/2)) (Hc x):=by
  let t:=Real.pi/2
  let u:=U x
  let D:=registeredAngleD U t x
  let A:=actualRankA stationTime (w t x) D
  let B:=actualRankB stationTime (w t x)
  have χ:chiAngle u t=u:=kn_sZero_actual_angle_uses_U u
  have d:D≠0:=by change Complex.normSq (chiAngle u t)≠0;rw [χ];exact (Complex.normSq_pos.mpr un).ne'
  have ab:A*B=1:=actual_rank_right_inverse stationTime (w t x) D d wr
  have formula:realFrameComplexPull B (registeredAngleFirst U Φ F Hc w t x)=scaleForm (star u) (writtenAngleZFirst u (Φ x) (F x) (Hc x) t):=by
    change realFrameComplexPull B (scaleForm (star (chiAngle u t)) (realFrameComplexPull A _))=_
    rw [χ,actual_sZero_pull_scales_back A B ab]
  rw [show registeredAngleFirst U Φ F Hc w t x=0 from erase] at formula
  have cc:cosAngle t=0:=by simp [t,cosAngle]
  have denom:denominator u 0=u:=by simp [denominator]
  funext i j
  have entry:=congrArg (fun m:Two=>m i j) formula
  have empty:realFrameComplexPull B (0:Two) i j=0:=by simp [realFrameComplexPull,pullActualTwo]
  rw [empty] at entry
  have zero:writtenAngleZFirst u (Φ x) (F x) (Hc x) t i j=0:=(mul_eq_zero.mp entry.symm).resolve_left (star_ne_zero.mpr un)
  change F x i j-Φ x*gAngle u (Hc x i j) t=0 at zero
  have term:gAngle u (Hc x i j) t= -(Hc x i j)/(2*u):=by unfold gAngle rotatedG;rw [cc,denom];ring
  rw [ph,term] at zero
  rw [sub_eq_zero.mp zero]
  change β*u*(-Hc x i j/(2*u))= -(β/2)*Hc x i j
  field_simp [show u≠0 from un]
end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_the_full_original_complex_Maxwell_form_is_the_signed_physical_charge_multiple_of_the_same_corrected_Killing_form_from_the_vanishing_first_field_pointwise_at_every_nonzero_Ernst_denominator
