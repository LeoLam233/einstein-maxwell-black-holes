import integration_tod3.StationaryActualRegisteredParamRational
import integration_tod3.StationaryActualWrittenSelfDual

/-! The rational residual really is the same signed (g',F'_1,F'_2)
physical angular residual, with the physical a²=sin²θ exactly. -/
namespace EMClassification.Tod3.StationaryTransform
open StationaryRicci Tod4
open scoped BigOperators
noncomputable section

theorem actual_pullConstant_scale (A : Ix→Ix→ℂ) (P : Two) (a : ℂ) :
    pullActualTwo A (scaleForm a P)=scaleForm a (pullActualTwo A P) := by
  funext i j
  unfold pullActualTwo scaleForm
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro u _
  apply Finset.sum_congr rfl; intro v _
  ring

def registeredParamAnglePrimitive (wp : SpaceTimeModel→ℝ→V4) (t : ℝ) (x : SpaceTimeModel) : V4 :=
  wp x (Real.cos t)

theorem actual_registered_angle_as_parameter
    (g : Cov2) (U Φ : SpaceTimeModel→ℂ) (F H : SpaceTimeModel→Two)
    (wp : SpaceTimeModel→ℝ→V4) (t : ℝ) (x : SpaceTimeModel) :
    registeredParamMetric g U wp (Real.cos t)=registeredAngleMetric g U (registeredParamAnglePrimitive wp) t ∧
    registeredParamFirstComplex U Φ F H wp x (Real.cos t)=
      registeredAngleFirst U Φ F H (registeredParamAnglePrimitive wp) t x ∧
    (chiAngle (U x) t≠0 → registeredAngleSecond U H (registeredParamAnglePrimitive wp) t x=
      scaleForm (sinAngle t) (registeredParamSecondNoAmplitude U H wp x (Real.cos t))) := by
  have D (y : SpaceTimeModel) : (registeredAngleDenPoly U).eval y (Real.cos t)=registeredAngleD U t y :=
    actual_registered_den_poly_eval U y (Real.cos t)
  refine ⟨?_,?_,fun hχ=>?_⟩
  · funext y
    unfold registeredParamMetric registeredAngleMetric transformedPhysicalMetric
    rw [D y]
    rfl
  · unfold registeredParamFirstComplex registeredAngleFirst rankScaledField rankUnscaledField
    rw [D x]
    rfl
  · unfold registeredAngleSecond rankScaledField rankUnscaledField registeredParamSecondNoAmplitude
    rw [D x]
    have eq :
        writtenAngleZSecond (U x) (H x) t=
          scaleForm (sinAngle t) (fun i j=> -(H x i j)/(2*registeredChiParameter U x (Real.cos t))) := by
      funext i j
      unfold writtenAngleZSecond
      rw [exact_auxiliary_secondZ _ _ _ _ hχ]
      unfold scaleForm registeredChiParameter
      change -sinAngle t*H x i j/(2*denominator (U x) (cosAngle t))=
        sinAngle t*(-H x i j/(2*denominator (U x) (cosAngle t)))
      ring
    let A : Ix→Ix→ℂ := fun a i=>(actualRankA stationTime (wp x (Real.cos t)) (registeredAngleD U t x) a i:ℂ)
    change scaleForm (star (chiAngle (U x) t)) (pullActualTwo A (writtenAngleZSecond (U x) (H x) t))=
      scaleForm (sinAngle t) (scaleForm (star (registeredChiParameter U x (Real.cos t)))
        (pullActualTwo A (fun i j=> -(H x i j)/(2*registeredChiParameter U x (Real.cos t)))))
    rw [eq,actual_pullConstant_scale]
    funext i j
    unfold scaleForm
    change star (chiAngle (U x) t)*(sinAngle t*_) = sinAngle t*(star (chiAngle (U x) t)*_)
    ring

theorem actual_twoFieldSource_same_physical
    (g : Cov2) (P Q : SpaceTimeModel→Two) (x : SpaceTimeModel) (J : R4)
    (hJ : IsUnit J.det) (hMet : g x=J.transpose*ηLorentzFour*J) (hInv : IsUnit (g x).det)
    (pS : skew (P x)) (qS : skew (Q x)) (pD : IsWrittenSelfDual g P x) (qD : IsWrittenSelfDual g Q x)
    (i j : Ix) :
    actualTwoFieldSource (g x)⁻¹ (P x) (Q x) i j=
      2*(emStress g (readRealTwo P) x i j+emStress g (readRealTwo Q) x i j) := by
  rw [actualTwoFieldSource_reads,
    actual_signed_dual_quadratic_source g (readRealTwo P) x J 1 (Or.inl rfl) hJ hMet hInv
      (P x) pS (actual_writtenHodge_as_physicalPoint g P x pD.1) rfl i j,
    actual_signed_dual_quadratic_source g (readRealTwo Q) x J 1 (Or.inl rfl) hJ hMet hInv
      (Q x) qS (actual_writtenHodge_as_physicalPoint g Q x qD.1) rfl i j]
  ring

theorem actual_registered_residual_as_angle
    (g₀ : Cov2) (U Φ : SpaceTimeModel→ℂ) (F H : SpaceTimeModel→Two)
    (wp : SpaceTimeModel→ℝ→V4) (t : ℝ) (x : SpaceTimeModel)
    (hχ : chiAngle (U x) t≠0)
    (J : R4) (hJ : IsUnit J.det)
    (hMet : registeredParamMetric g₀ U wp (Real.cos t) x=J.transpose*ηLorentzFour*J)
    (hInv : IsUnit (registeredParamMetric g₀ U wp (Real.cos t) x).det)
    (ps : skew (registeredAngleFirst U Φ F H (registeredParamAnglePrimitive wp) t x))
    (qs : skew (registeredAngleSecond U H (registeredParamAnglePrimitive wp) t x))
    (pd : IsWrittenSelfDual (registeredParamMetric g₀ U wp (Real.cos t))
      (registeredAngleFirst U Φ F H (registeredParamAnglePrimitive wp) t) x)
    (qd : IsWrittenSelfDual (registeredParamMetric g₀ U wp (Real.cos t))
      (registeredAngleSecond U H (registeredParamAnglePrimitive wp) t) x) :
    registeredParamResidual g₀ U Φ F H wp x (Real.cos t)=
      trueWrittenAngleResidual (registeredAngleMetric g₀ U (registeredParamAnglePrimitive wp))
        (fun t=>registeredAngleFirst U Φ F H (registeredParamAnglePrimitive wp) t x)
        (fun t=>registeredAngleSecond U H (registeredParamAnglePrimitive wp) t x) x t := by
  let g := registeredParamMetric g₀ U wp (Real.cos t)
  let w := registeredParamAnglePrimitive wp
  let P := registeredAngleFirst U Φ F H w t
  let Q := registeredAngleSecond U H w t
  let P₀ := fun y=>registeredParamFirstComplex U Φ F H wp y (Real.cos t)
  let Q₀ := fun y=>registeredParamSecondNoAmplitude U H wp y (Real.cos t)
  obtain ⟨metr,p,q⟩ := actual_registered_angle_as_parameter g₀ U Φ F H wp t x
  have p0 : readRealTwo P₀ x=readRealTwo P x :=
    congrArg (fun R : Two=>complexReMatrix R) p
  have q0 : readRealTwo Q x=scaledPhysicalForm (Real.sin t) (readRealTwo Q₀) x := by
    ext i j
    have qx := congrArg (fun r : Two=>r i j) (q hχ)
    change Q x i j=(Real.sin t:ℂ)*Q₀ x i j at qx
    change (Q x i j).re=Real.sin t*(Q₀ x i j).re
    rw [qx,Complex.mul_re,Complex.ofReal_im,zero_mul,sub_zero,Complex.ofReal_re]
  have a2 : (Real.sin t)^2=1-(Real.cos t)^2 := by nlinarith [Real.sin_sq_add_cos_sq t]
  ext i j
  change ricci g x i j-2*(emStress g (readRealTwo P₀) x i j+
      (1-(Real.cos t)^2)*emStress g (readRealTwo Q₀) x i j)=
    ricci (registeredAngleMetric g₀ U w t) x i j-
      actualTwoFieldSource (registeredAngleMetric g₀ U w t x)⁻¹ (P x) (Q x) i j
  have eg : registeredAngleMetric g₀ U w t=g := metr.symm
  rw [eg,actual_twoFieldSource_same_physical g P Q x J hJ hMet hInv ps qs pd qd]
  have ep : emStress g (readRealTwo P₀) x i j=emStress g (readRealTwo P) x i j := by
    simp only [emStress,raiseTwo,p0]
  have eq : emStress g (readRealTwo Q) x i j=
      emStress g (scaledPhysicalForm (Real.sin t) (readRealTwo Q₀)) x i j := by
    simp only [emStress,raiseTwo,q0]
  rw [ep,eq,actual_emStress_scale_field,a2]

#print axioms actual_registered_angle_as_parameter
#print axioms actual_twoFieldSource_same_physical
#print axioms actual_registered_residual_as_angle
end
end EMClassification.Tod3.StationaryTransform

