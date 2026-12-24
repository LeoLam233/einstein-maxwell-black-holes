import integration_tod3.StationaryActualShiftedKillingField
import integration_tod3.StationaryActualQuadraticPrimitive

/-! C30R Eq. (mc)'s physical precursor. This is the real part of
the same two fields and same actual Θ, in the same g', with the
original factor a/(2 λ D). No division by a is used. -/
namespace EMClassification.Tod3.StationaryTransform
open StationaryRicci
open scoped BigOperators
noncomputable section

def registeredContactLambda (t : ℝ) : ℝ := (1-Real.cos t)/(1+Real.cos t)

theorem actual_registered_theta_Re_overChi
    (U : SpaceTimeModel→ℂ) (H : SpaceTimeModel→Two) (t : ℝ) (x : SpaceTimeModel)
    (hχ : chiAngle (U x) t≠0) (i j : Ix) :
    (registeredPrimitiveTheta U H (Real.cos t) x i j).re =
      (Real.cos t-1)*registeredAngleD U t x*
        ((1/chiAngle (U x) t)*H x i j).re := by
  let c := Real.cos t
  let χ := chiAngle (U x) t
  let D := registeredAngleD U t x
  have h := actual_theta_conjugate_pair_is_rotated_G (U x) (H x i j) t hχ
  have q := congrArg Complex.re h
  simp only [Complex.ofReal_re] at q
  have cRead : cAngle (H x i j) t=(((c:ℂ)-1)/2)*H x i j := by
    unfold cAngle cosAngle c
    ring
  have q0 : (registeredPrimitiveTheta U H c x i j).re=2*D*(gAngle (U x) (H x i j) t).re := by
    change (star (chiAngle (U x) t)*((((c:ℂ)-1)/2)*H x i j)+
      chiAngle (U x) t*star ((((c:ℂ)-1)/2)*H x i j)).re=_
    rw [←cRead]
    exact q
  have e : gAngle (U x) (H x i j) t=(((c-1)/2:ℝ):ℂ)*((1/χ)*H x i j) := by
    unfold gAngle rotatedG
    change ((c:ℂ)-1)*H x i j/(2*χ)=(((c-1)/2:ℝ):ℂ)*((1/χ)*H x i j)
    push_cast
    ring
  rw [q0,e,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  unfold c D χ
  ring

theorem actual_rankUnscaled_re_scaleAt
    (T w : SpaceTimeModel→V4) (D : SpaceTimeModel→ℝ) (x : SpaceTimeModel)
    (P Q : SpaceTimeModel→Two) (b : ℝ)
    (eq : ∀ i j,(P x i j).re=b*(Q x i j).re) (i j : Ix) :
    (rankUnscaledField T w D P x i j).re=b*(rankUnscaledField T w D Q x i j).re := by
  let A := actualRankA (T x) (w x) (D x)
  have e : complexReMatrix (P x)=b • complexReMatrix (Q x) := by
    ext a c
    exact eq a c
  change (pullActualTwo (fun a i=>(A a i:ℂ)) (P x) i j).re=
    b*(pullActualTwo (fun a i=>(A a i:ℂ)) (Q x) i j).re
  rw [actual_rank_complex_as_real_Pull A (P x) i j,actual_rank_complex_as_real_Pull A (Q x) i j]
  change (A.transpose*complexReMatrix (P x)*A) i j=
    b*(A.transpose*complexReMatrix (Q x)*A) i j
  rw [e,mul_smul_comm,smul_mul_assoc]
  rfl

theorem actual_curvField_same_shifted_Killing
    (g : Cov2) (U Φ : SpaceTimeModel→ℂ) (F H : SpaceTimeModel→Two)
    (w : ℝ→SpaceTimeModel→V4) (t : ℝ) (x : SpaceTimeModel)
    (hf : stationaryNorm (g x) stationTime=1-2*(U x).re+Complex.normSq (Φ x))
    (hχ : chiAngle (U x) t≠0)
    (h1 : Real.cos t≠1) (h2 : Real.cos t≠ -1)
    (Kread : ∀ i j,(registeredMovedKilling g U Φ F H w t x i j).re=
      writtenZetaExterior (writtenStationaryY (registeredAngleMetric g U w t)) x i j)
    (i j : Ix) :
    (addForms (registeredAngleSecond U H w t x)
      (scaleForm (star (writtenAngleQFirst (U x) (Φ x) t)) (registeredAngleFirst U Φ F H w t x)) i j).re =
    (Real.sin t/2)*writtenZetaExterior (writtenStationaryY (registeredAngleMetric g U w t)) x i j+
      (Real.sin t/(2*registeredContactLambda t*registeredAngleD U t x))*
        (rankUnscaledField (fun _=>stationTime) (w t) (registeredAngleD U t)
          (registeredPrimitiveTheta U H (Real.cos t)) x i j).re := by
  let W := fun y=>scaleForm (1/chiAngle (U y) t) (H y)
  let Θ := registeredPrimitiveTheta U H (Real.cos t)
  let D := registeredAngleD U t x
  let s := Real.cos t
  have pull := actual_rankUnscaled_re_scaleAt (fun _=>stationTime) (w t) (registeredAngleD U t) x
    Θ W ((s-1)*D) (actual_registered_theta_Re_overChi U H t x hχ) i j
  have D0 : D≠0 := (Complex.normSq_pos.mpr hχ).ne'
  have h₁ : 1-s≠0 := sub_ne_zero.mpr (Ne.symm h1)
  have h₂ : 1+s≠0 := by intro e; apply h2; linarith
  have price : -(Real.sin t*(1+s)/2)=
      Real.sin t/(2*registeredContactLambda t*D)*((s-1)*D) := by
    change _=Real.sin t/(2*((1-s)/(1+s))*D)*((s-1)*D)
    field_simp [h₁,h₂,D0]
    ring
  rw [actual_registered_curvForm_complex g U Φ F H w t x hf hχ]
  unfold addForms scaleForm
  change (((sinAngle t/2)*registeredMovedKilling g U Φ F H w t x i j)+
    (-(sinAngle t*(1+cosAngle t)/2))*rankUnscaledField (fun _=>stationTime) (w t) (registeredAngleD U t) W x i j).re=_
  have ca : sinAngle t/2=((Real.sin t/2:ℝ):ℂ) := by simp only [Complex.ofReal_div,Complex.ofReal_ofNat,sinAngle]
  have cb : -(sinAngle t*(1+cosAngle t)/2)=((-(Real.sin t*(1+s)/2):ℝ):ℂ) := by
    simp only [Complex.ofReal_neg,Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_add,
      Complex.ofReal_one,Complex.ofReal_ofNat,sinAngle,cosAngle,s]
  rw [ca,cb]
  simp only [Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  rw [Kread i j,price,pull]
  ring

#print axioms actual_registered_theta_Re_overChi
#print axioms actual_curvField_same_shifted_Killing
end
end EMClassification.Tod3.StationaryTransform

