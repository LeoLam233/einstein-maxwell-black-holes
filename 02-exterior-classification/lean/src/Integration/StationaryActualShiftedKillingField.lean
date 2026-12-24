import integration_tod3.StationaryActualRationalAngleRead
import integration_tod3.StationaryActualPrimitiveAngleReceipts

/-! Eq. (shifted-killing) and the complex coefficient underlying
Eq. (mc), in the actual rotated chart frames. The real exterior
identity needed by the horizontal geometry is the supplied true
Killing exterior read, not an independent curvature field. -/
namespace EMClassification.Tod3.StationaryTransform
open StationaryRicci
open scoped BigOperators
noncomputable section

theorem actual_pullConstant_add (A : Ix→Ix→ℂ) (P Q : Two) :
    pullActualTwo A (addForms P Q)=addForms (pullActualTwo A P) (pullActualTwo A Q) := by
  funext i j
  unfold pullActualTwo addForms
  simp only [mul_add,Finset.sum_add_distrib]

def registeredAngleKillingCombo (g : Cov2) (U Φ : SpaceTimeModel→ℂ) (F H : SpaceTimeModel→Two)
    (t : ℝ) : SpaceTimeModel→Two :=
  fun x=>writtenAngleKillingCombo (U x) (Φ x) (stationaryNorm (g x) stationTime) (F x) (H x) t

def registeredMovedKilling (g : Cov2) (U Φ : SpaceTimeModel→ℂ) (F H : SpaceTimeModel→Two)
    (w : ℝ→SpaceTimeModel→V4) (t : ℝ) : SpaceTimeModel→Two :=
  rankUnscaledField (fun _=>stationTime) (w t) (registeredAngleD U t)
    (registeredAngleKillingCombo g U Φ F H t)

theorem actual_registered_shiftedKilling_identity
    (g : Cov2) (U Φ : SpaceTimeModel→ℂ) (F H : SpaceTimeModel→Two)
    (w : ℝ→SpaceTimeModel→V4) (t : ℝ) (x : SpaceTimeModel)
    (hf : stationaryNorm (g x) stationTime=1-2*(U x).re+Complex.normSq (Φ x))
    (hχ : chiAngle (U x) t≠0) :
    addForms (scaleForm (star (writtenAngleQFirst (U x) (Φ x) t)) (registeredAngleFirst U Φ F H w t x))
      (scaleForm (star (writtenAngleQSecond (U x) t)) (registeredAngleSecond U H w t x)) =
    scaleForm (sinAngle t/2) (registeredMovedKilling g U Φ F H w t x) := by
  let A : Ix→Ix→ℂ := fun a i=>(actualRankA stationTime (w t x) (registeredAngleD U t x) a i:ℂ)
  let f := stationaryNorm (g x) stationTime
  let χ := chiAngle (U x) t
  let u := writtenAngleQFirst (U x) (Φ x) t
  let v := writtenAngleQSecond (U x) t
  let P := writtenAngleZFirst (U x) (Φ x) (F x) (H x) t
  let Q := writtenAngleZSecond (U x) (H x) t
  let K := writtenAngleKillingCombo (U x) (Φ x) f (F x) (H x) t
  have h := congrArg (pullActualTwo A)
    (actual_manuscript_angle_shifted_pair (U x) (Φ x) (F x) (H x) f t hf hχ)
  simp only [actual_pullConstant_add,actual_pullConstant_scale] at h
  change addForms (scaleForm (star u) (scaleForm (star χ) (pullActualTwo A P)))
    (scaleForm (star v) (scaleForm (star χ) (pullActualTwo A Q)))=
      scaleForm (sinAngle t/2) (pullActualTwo A K)
  simpa only [Complex.ofReal_div,Complex.ofReal_ofNat,sinAngle] using h

theorem actual_register_second_shifted_complement
    (U : SpaceTimeModel→ℂ) (H : SpaceTimeModel→Two) (w : ℝ→SpaceTimeModel→V4)
    (t : ℝ) (x : SpaceTimeModel) (hχ : chiAngle (U x) t≠0) :
    scaleForm (1-star (writtenAngleQSecond (U x) t)) (registeredAngleSecond U H w t x)=
      scaleForm (-(sinAngle t*(1+cosAngle t)/2))
        (rankUnscaledField (fun _=>stationTime) (w t) (registeredAngleD U t)
          (fun y=>scaleForm (1/chiAngle (U y) t) (H y)) x) := by
  let χ := chiAngle (U x) t
  let A : Ix→Ix→ℂ := fun a i=>(actualRankA stationTime (w t x) (registeredAngleD U t x) a i:ℂ)
  have rhs : writtenAngleZSecond (U x) (H x) t=scaleForm (-(sinAngle t/2/χ)) (H x) := by
    funext i j
    unfold writtenAngleZSecond
    rw [exact_auxiliary_secondZ _ _ _ _ hχ]
    change -sinAngle t*H x i j/(2*χ)= -(sinAngle t/2/χ)*H x i j
    ring
  change scaleForm (1-star (writtenAngleQSecond (U x) t))
    (scaleForm (star χ) (pullActualTwo A (writtenAngleZSecond (U x) (H x) t)))=
      scaleForm (-(sinAngle t*(1+cosAngle t)/2)) (pullActualTwo A (scaleForm (1/χ) (H x)))
  rw [rhs,actual_pullConstant_scale,actual_pullConstant_scale]
  funext i j
  unfold writtenAngleQSecond scaleForm
  change (1-star (1-(1+cosAngle t)/χ))*(star χ*(-(sinAngle t/2/χ)*pullActualTwo A (H x) i j))=
    -(sinAngle t*(1+cosAngle t)/2)*(1/χ*pullActualTwo A (H x) i j)
  have sc : star (cosAngle t)=cosAngle t := by
    change star ((Real.cos t:ℝ):ℂ)=((Real.cos t:ℝ):ℂ)
    exact Complex.conj_ofReal _
  have si : star χ⁻¹=(star χ)⁻¹ := map_inv₀ (starRingEnd ℂ) χ
  have hc : star ((1+cosAngle t)/χ)=(1+cosAngle t)/star χ := by
    simp only [div_eq_mul_inv,star_mul,si,star_add,star_one,sc,mul_comm]
  rw [star_sub,star_one,hc]
  have χb : star χ≠0 := by simpa only [star_ne_zero] using hχ
  field_simp [χb,hχ]
  ring

theorem actual_registered_curvForm_complex
    (g : Cov2) (U Φ : SpaceTimeModel→ℂ) (F H : SpaceTimeModel→Two)
    (w : ℝ→SpaceTimeModel→V4) (t : ℝ) (x : SpaceTimeModel)
    (hf : stationaryNorm (g x) stationTime=1-2*(U x).re+Complex.normSq (Φ x))
    (hχ : chiAngle (U x) t≠0) :
    addForms (registeredAngleSecond U H w t x)
      (scaleForm (star (writtenAngleQFirst (U x) (Φ x) t)) (registeredAngleFirst U Φ F H w t x)) =
    addForms (scaleForm (sinAngle t/2) (registeredMovedKilling g U Φ F H w t x))
      (scaleForm (-(sinAngle t*(1+cosAngle t)/2))
        (rankUnscaledField (fun _=>stationTime) (w t) (registeredAngleD U t)
          (fun y=>scaleForm (1/chiAngle (U y) t) (H y)) x)) := by
  rw [←actual_registered_shiftedKilling_identity g U Φ F H w t x hf hχ,
    ←actual_register_second_shifted_complement U H w t x hχ]
  funext i j
  unfold addForms scaleForm
  ring

#print axioms actual_registered_shiftedKilling_identity
#print axioms actual_register_second_shifted_complement
#print axioms actual_registered_curvForm_complex
end
end EMClassification.Tod3.StationaryTransform

