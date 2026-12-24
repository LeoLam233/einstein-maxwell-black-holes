import TOD2_REALIZATION_KN_OFFSHELL_S0_TRANSFORMED_COMPLEX_COEFFICIENT_R4
import integration_tod3.StationaryActualRationalAngleRead

/-! Invert the production auxiliary rotation at cos t=0 using its
actual finite rank map. No β division, no stationary-norm division,
and no premise that the original Maxwell field has model form. -/
namespace EMClassification.Tod3.Recovery
open StationaryTransform StationaryRicci KNConverse
open scoped BigOperators
noncomputable section
set_option autoImplicit false

abbrev realFrameComplexPull (A : R4) (F : Two) :=
  pullActualTwo (fun a i=>(A a i:ℂ)) F

theorem actual_complex_pull_inverse_composition (A B : R4) (AB : A*B=1) (F : Two) :
    realFrameComplexPull B (realFrameComplexPull A F)=F := by
  have BT : B.transpose*A.transpose=1 := by
    simpa only [Matrix.transpose_mul,Matrix.transpose_one] using congrArg Matrix.transpose AB
  have same (W : R4) : B.transpose*(A.transpose*W*A)*B=W := by
    calc
      _=(B.transpose*A.transpose)*W*(A*B) := by noncomm_ring
      _=_ := by rw [BT,AB,one_mul,mul_one]
  unfold realFrameComplexPull
  funext i j
  apply Complex.ext
  · have e : Matrix.of (fun a b=>(pullActualTwo (fun c k=>(A c k:ℂ)) F a b).re)=
        A.transpose*Matrix.of (fun a b=>(F a b).re)*A := by
      ext a b
      exact actual_rank_complex_as_real_Pull A F a b
    rw [actual_rank_complex_as_real_Pull,e,same]
    rfl
  · have e : Matrix.of (fun a b=>(pullActualTwo (fun c k=>(A c k:ℂ)) F a b).im)=
        A.transpose*Matrix.of (fun a b=>(F a b).im)*A := by
      ext a b
      exact actual_rank_complex_as_imag_Pull A F a b
    rw [actual_rank_complex_as_imag_Pull,e,same]
    rfl

theorem actual_sZero_pull_scales_back (A B : R4) (AB : A*B=1) (Z : Two) (u : ℂ) :
    realFrameComplexPull B (scaleForm u (realFrameComplexPull A Z))=scaleForm u Z := by
  unfold realFrameComplexPull
  rw [actual_pullConstant_scale]
  exact congrArg (scaleForm u) (actual_complex_pull_inverse_composition A B AB Z)

set_option maxHeartbeats 850000 in
theorem actual_sZero_stationary_old_Maxwell_inverse
    (U Φ : SpaceTimeModel→ℂ) (F H : SpaceTimeModel→Two)
    (w : ℝ→SpaceTimeModel→V4) (x : SpaceTimeModel) (β : ℂ)
    (hu : U x≠0) (hΦ : Φ x=β*U x)
    (hn : (∑ i,stationTime i*w (Real.pi/2) x i)=1-registeredAngleD U (Real.pi/2) x)
    (hZero : registeredAngleFirst U Φ F H w (Real.pi/2) x=0) :
    F x=scaleForm (β*(U x/star (U x)))
      (realFrameComplexPull (actualRankB stationTime (w (Real.pi/2) x))
        (registeredAngleSecond U H w (Real.pi/2) x)) := by
  let t := Real.pi/2
  let u := U x
  let D := registeredAngleD U t x
  let A := actualRankA stationTime (w t x) D
  let B := actualRankB stationTime (w t x)
  have χ : chiAngle u t=u := kn_sZero_actual_angle_uses_U u
  have d : D≠0 := by
    change Complex.normSq (chiAngle u t)≠0
    rw [χ]
    exact (Complex.normSq_pos.mpr hu).ne'
  have AB : A*B=1 := actual_rank_right_inverse stationTime (w t x) D d hn
  have hu' : star u≠0 := star_ne_zero.mpr hu
  have c : cosAngle t=0 := by unfold t cosAngle; simp
  have s : sinAngle t=1 := by unfold t sinAngle; simp
  have cD : denominator u 0=u := by simp [denominator]
  have F1 : realFrameComplexPull B (registeredAngleFirst U Φ F H w t x)=
      scaleForm (star u) (writtenAngleZFirst u (Φ x) (F x) (H x) t) := by
    change realFrameComplexPull B (scaleForm (star (chiAngle u t)) (realFrameComplexPull A _))=_
    rw [χ,actual_sZero_pull_scales_back A B AB]
  have F2 : realFrameComplexPull B (registeredAngleSecond U H w t x)=
      scaleForm (star u) (writtenAngleZSecond u (H x) t) := by
    change realFrameComplexPull B (scaleForm (star (chiAngle u t)) (realFrameComplexPull A _))=_
    rw [χ,actual_sZero_pull_scales_back A B AB]
  have Z : writtenAngleZFirst u (Φ x) (F x) (H x) t=0 := by
    rw [show registeredAngleFirst U Φ F H w t x=0 from hZero] at F1
    funext i j
    have V := congrArg (fun Q : Two=>Q i j) F1
    have nv : realFrameComplexPull B (0 : Two) i j=0 := by
      simp [realFrameComplexPull,pullActualTwo]
    rw [nv] at V
    exact (mul_eq_zero.mp V.symm).resolve_left hu'
  have FH (i j : Ix4) : F x i j= -(β*(H x i j))/2 := by
    have V := congrArg (fun Q : Two=>Q i j) Z
    change F x i j-Φ x*gAngle u (H x i j) t=0 at V
    have G : gAngle u (H x i j) t=(-H x i j)/(2*u) := by
      unfold gAngle rotatedG
      rw [c,cD]
      ring
    rw [hΦ,G] at V
    rw [sub_eq_zero.mp V]
    have uh : u≠0 := hu
    change β*u*(-H x i j/(2*u))=-(β*H x i j)/2
    field_simp [uh]
  rw [F2]
  funext i j
  rw [FH]
  unfold scaleForm writtenAngleZSecond
  rw [c,s,exact_auxiliary_secondZ u 0 1 _ (cD.symm ▸ hu),cD]
  change -(β*H x i j)/2=β*(u/star u)*(star u*(-1*H x i j/(2*u)))
  have un : u≠0 := hu
  field_simp [un,hu']

#print axioms actual_complex_pull_inverse_composition
#print axioms actual_sZero_pull_scales_back
#print axioms actual_sZero_stationary_old_Maxwell_inverse
end
end EMClassification.Tod3.Recovery