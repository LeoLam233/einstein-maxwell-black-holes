import integration_tod3.StationaryActualCurvFieldPhysical
import integration_tod3.StationaryActualMovedKillingRead
import integration_tod3.RecoveryActualSZeroStationaryInverse
namespace EMClassification.Tod3.Recovery
open Set Filter StationaryTransform StationaryRicci KNConverse
open scoped Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000

theorem kn_actual_at_zero_cosine_the_real_unpulled_shifted_Killing_combination_minus_H_over_U_is_the_original_Killing_exterior_plus_the_true_projective_mass_weight_times_Theta
    (g:Cov2) (U Φ:SpaceTimeModel→ℂ) (F H:SpaceTimeModel→Two) (x:SpaceTimeModel) (u:U x≠0)
    (old:∀i j,(H x i j+2*star (Φ x)*F x i j).re=writtenZetaExterior (writtenStationaryY g) x i j):
    let t:=Real.pi/2
    let f:=stationaryNorm (g x) stationTime
    let d:=registeredAngleD U t x
    let θ:=complexReMatrix (registeredPrimitiveTheta U H 0 x)
    let L:=registeredAngleKillingCombo g U Φ F H t x
    let B:=scaleForm (1/U x) (H x)
    complexReMatrix L-complexReMatrix B=writtenZetaExterior (writtenStationaryY g) x+((1-f)/d) • θ:=by
  intro t f d θ L B
  have co:cosAngle t=0:=by simp [t,cosAngle]
  have cos:Real.cos t=0:=Real.cos_pi_div_two
  have ch:chiAngle (U x) t=U x:=kn_sZero_actual_angle_uses_U _
  have dn:d≠0:=by change Complex.normSq (chiAngle (U x) t)≠0;rw [ch];exact (Complex.normSq_pos.mpr u).ne'
  ext i j
  have h:gAngle (U x) (H x i j) t= -(B i j)/2:=by
    unfold gAngle rotatedG
    rw [co,show denominator (U x) 0=U x by simp [denominator]]
    unfold B scaleForm
    ring
  have l:L i j-B i j=(H x i j+2*star (Φ x)*F x i j)+((f:ℂ)-1)*(B i j):=by
    change (H x i j+2*star (Φ x)*F x i j-2*(f:ℂ)*gAngle (U x) (H x i j) t)-B i j=_
    rw [h];ring
  have a:θ i j= -d*(B i j).re:=by
    have z:=actual_registered_theta_Re_overChi U H t x (ch.symm ▸ u) i j
    rw [cos,ch] at z
    change (registeredPrimitiveTheta U H 0 x i j).re= -d*((1/U x)*H x i j).re
    rw [z];ring
  have real:(L i j).re-(B i j).re=writtenZetaExterior (writtenStationaryY g) x i j+(f-1)*(B i j).re:=by
    rw [←Complex.sub_re,l,Complex.add_re,old,Complex.mul_re,Complex.sub_re,Complex.ofReal_re,Complex.one_re,Complex.sub_im,Complex.ofReal_im,Complex.one_im,sub_self,zero_mul,sub_zero]
  change (L i j).re-(B i j).re=writtenZetaExterior (writtenStationaryY g) x i j+((1-f)/d)*θ i j
  rw [real,a]
  field_simp [dn];ring

theorem kn_actual_the_two_registered_fields_in_their_same_horizontal_real_combination_equal_a_single_rank_pull_of_the_old_Killing_differential_and_the_true_mass_scaled_gravitational_curvature_at_any_event
    (g:Cov2) (U Φ:SpaceTimeModel→ℂ) (F H:SpaceTimeModel→Two) (w:ℝ→SpaceTimeModel→V4) (x:SpaceTimeModel)
    (u:U x≠0) (mass:stationaryNorm (g x) stationTime=1-2*(U x).re+Complex.normSq (Φ x))
    (old:∀i j,(H x i j+2*star (Φ x)*F x i j).re=writtenZetaExterior (writtenStationaryY g) x i j):
    let t:=Real.pi/2
    let d:=registeredAngleD U t x
    let A:=actualRankA stationTime (w t x) d
    let q:=writtenAngleQFirst (U x) (Φ x) t
    let S:=addForms (registeredAngleSecond U H w t x) (scaleForm (star q) (registeredAngleFirst U Φ F H w t x))
    let k:=(1-stationaryNorm (g x) stationTime)/d
    (2:ℝ) • complexReMatrix S=A.transpose*(writtenZetaExterior (writtenStationaryY g) x+k • complexReMatrix (registeredPrimitiveTheta U H 0 x))*A:=by
  intro t d A q S k
  let L:=registeredAngleKillingCombo g U Φ F H t x
  let B:=scaleForm (1/U x) (H x)
  have ch:chiAngle (U x) t=U x:=kn_sZero_actual_angle_uses_U _
  have co:cosAngle t=0:=by simp [t,cosAngle]
  have si:sinAngle t=1:=by simp [t,sinAngle]
  have combo:=actual_registered_curvForm_complex g U Φ F H w t x mass (ch.symm ▸ u)
  have raw:=kn_actual_at_zero_cosine_the_real_unpulled_shifted_Killing_combination_minus_H_over_U_is_the_original_Killing_exterior_plus_the_true_projective_mass_weight_times_Theta g U Φ F H x u old
  change complexReMatrix L-complexReMatrix B=_ at raw
  rw [←raw,Matrix.mul_sub,Matrix.sub_mul]
  ext i j
  have r:=congrArg (fun b:Two=>b i j) combo
  change S i j=(sinAngle t/2)*realFrameComplexPull A L i j+
    (-(sinAngle t*(1+cosAngle t)/2))*realFrameComplexPull A (scaleForm (1/chiAngle (U x) t) (H x)) i j at r
  rw [ch,si,co] at r
  change 2*(S i j).re=(A.transpose*complexReMatrix L*A) i j-(A.transpose*complexReMatrix B*A) i j
  have rep(Z:Two):(A.transpose*complexReMatrix Z*A) i j=(realFrameComplexPull A Z i j).re:=(actual_rank_complex_as_real_Pull A Z i j).symm
  rw [rep,rep]
  have zr:=congrArg Complex.re r
  change (S i j).re=((1/2:ℂ)*realFrameComplexPull A L i j+(-(1*(1+0)/2):ℂ)*realFrameComplexPull A B i j).re at zr
  rw [zr,Complex.add_re,Complex.mul_re,Complex.mul_re]
  norm_num; ring

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_the_two_registered_fields_in_their_same_horizontal_real_combination_equal_a_single_rank_pull_of_the_old_Killing_differential_and_the_true_mass_scaled_gravitational_curvature_at_any_event
