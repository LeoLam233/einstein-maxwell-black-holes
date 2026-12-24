import integration_tod3.StationaryActualAngleReferenceStress
import integration_tod3.StationaryShiftedKillingCoefficient
import integration_tod3.StationaryActualSignedSource

/-! Actual scalar coefficients of the C30R angle family at one
spacetime point. Both q slots are the manuscript's functions
of χ and the same original potentials. There is no angular
division by a=sin θ, and no spatial division by f. -/
namespace EMClassification.Tod3.StationaryTransform
open Tod4
noncomputable section

def writtenAngleZFirst (U Φ : ℂ) (F H : Two) (t : ℝ) : Two :=
  fun i j=>F i j-Φ*gAngle U (H i j) t

def writtenAngleZSecond (U : ℂ) (H : Two) (t : ℝ) : Two :=
  fun i j=>secondZ U (cosAngle t) (sinAngle t) (H i j)

def writtenAngleQFirst (U Φ : ℂ) (t : ℝ) : ℂ := sinAngle t*Φ/chiAngle U t

def writtenAngleQSecond (U : ℂ) (t : ℝ) : ℂ := 1-(1+cosAngle t)/chiAngle U t

def writtenAngleKillingCombo (U Φ : ℂ) (f : ℝ) (F H : Two) (t : ℝ) : Two :=
  fun i j=>H i j+2*star Φ*F i j-2*(f:ℂ)*gAngle U (H i j) t

theorem actual_manuscript_angle_shifted_pair (U Φ : ℂ) (F H : Two) (f t : ℝ)
    (hf : f=1-2*U.re+Complex.normSq Φ) (hχ : chiAngle U t≠0) :
    addForms (scaleForm (star (writtenAngleQFirst U Φ t))
      (scaleForm (star (chiAngle U t)) (writtenAngleZFirst U Φ F H t)))
      (scaleForm (star (writtenAngleQSecond U t))
      (scaleForm (star (chiAngle U t)) (writtenAngleZSecond U H t))) =
    scaleForm ((Real.sin t/2 : ℝ):ℂ) (writtenAngleKillingCombo U Φ f F H t) := by
  funext i j
  have h := actual_shifted_killing_slots U Φ (F i j) (H i j) (Real.cos t) (Real.sin t) f hf hχ
  let χ := chiAngle U t
  change 2*(star ((Real.sin t:ℂ)*Φ/χ)*(star χ*(F i j-Φ/χ*((Real.cos t-1:ℝ):ℂ)/2*H i j))+
      star (1-(1+(Real.cos t:ℂ))/χ)*(star χ*(-(Real.sin t:ℂ)*H i j/(2*χ)))) =
      (Real.sin t:ℂ)*(H i j+2*star Φ*F i j-2*(f:ℂ)*gAngle U (H i j) t) at h
  have first : writtenAngleZFirst U Φ F H t i j=
      F i j-Φ/χ*((Real.cos t-1:ℝ):ℂ)/2*H i j := by
    unfold writtenAngleZFirst gAngle rotatedG
    change F i j-Φ*(((Real.cos t:ℂ)-1)*H i j/(2*χ))=_
    rw [Complex.ofReal_sub,Complex.ofReal_one]
    ring
  have second : writtenAngleZSecond U H t i j= -(Real.sin t:ℂ)*H i j/(2*χ) :=
    exact_auxiliary_secondZ U (cosAngle t) (sinAngle t) (H i j) hχ
  change star ((Real.sin t:ℂ)*Φ/χ)*(star χ*(writtenAngleZFirst U Φ F H t i j))+
      star (1-(1+(Real.cos t:ℂ))/χ)*(star χ*(writtenAngleZSecond U H t i j)) =
      ((Real.sin t/2 : ℝ):ℂ)*(H i j+2*star Φ*F i j-2*(f:ℂ)*gAngle U (H i j) t)
  rw [first,second,Complex.ofReal_div]
  simp only [Complex.ofReal_ofNat]
  linear_combination h/2

theorem actual_signed_dual_source_pair_symmetry
    (g J : R4) (s : ℝ) (hs : s=1 ∨ s= -1)
    (hJ : IsUnit J.det) (hg : IsUnit g.det) (hMet : g=J.transpose*ηLorentzFour*J)
    (P Q : Two) (hPs : skew P) (hQs : skew Q)
    (hPd : physicalPointDual g (complexReMatrix P) s=complexImMatrix P)
    (hQd : physicalPointDual g (complexReMatrix Q) s=complexImMatrix Q) (b c : Ix) :
    sourcePair (fun i j=>(g⁻¹ : R4) i j) P Q b c=
      sourcePair (fun i j=>(g⁻¹ : R4) i j) Q P b c := by
  obtain ⟨L,hL,hGL,hN⟩ := actual_signed_dual_common_normal g J s hs hJ hMet
  obtain ⟨e,he⟩ := hN P hPs hPd
  obtain ⟨k,hk⟩ := hN Q hQs hQd
  have H := congrArg (fun M : R4=>M b c) (actual_Hermitian_true_symmetric g L P Q e k hg hL hGL he hk)
  simpa only [actual_sourcePairMatrix_read] using H

theorem actual_manuscript_reference_stress_angle
    (U Φ : ℂ) (F H : Two) (f θ : ℝ) (G : ℝ→RInv) (b c : Ix)
    (hf : f=1-2*U.re+Complex.normSq Φ) (hχ : chiAngle U θ≠0)
    (hG : ∀ i j,HasDerivAt (fun t=>G t i j)
      (-(trueNormSqAngleDerivative (chiAngle U θ) (-sinAngle θ*(1-U))/
        Complex.normSq (chiAngle U θ))*G θ i j) θ)
    (hS₁ : let χ := chiAngle U θ
      let X := scaleForm (writtenAngleQFirst U Φ θ) (scaleForm (star χ/χ) H)
      let Z := scaleForm (star χ) (writtenAngleZFirst U Φ F H θ)
      sourcePair (G θ) X Z b c=sourcePair (G θ) Z X b c)
    (hS₂ : let χ := chiAngle U θ
      let X := scaleForm (writtenAngleQSecond U θ) (scaleForm (star χ/χ) H)
      let Z := scaleForm (star χ) (writtenAngleZSecond U H θ)
      sourcePair (G θ) X Z b c=sourcePair (G θ) Z X b c) :
    let P : ℝ→Two := fun t=>scaleForm (star (chiAngle U t)) (writtenAngleZFirst U Φ F H t)
    let Q : ℝ→Two := fun t=>scaleForm (star (chiAngle U t)) (writtenAngleZSecond U H t)
    HasDerivAt (fun t=>sourcePair (G t) (P t) (P t) b c+sourcePair (G t) (Q t) (Q t) b c)
      (-sourcePair (G θ) (writtenAngleKillingCombo U Φ f F H θ) (Q θ) b c) θ := by
  exact actual_angle_reference_stress G (chiAngle U) (writtenAngleZFirst U Φ F H) (writtenAngleZSecond U H)
      (writtenAngleKillingCombo U Φ f F H θ) H (-sinAngle θ*(1-U))
      (writtenAngleQFirst U Φ θ) (writtenAngleQSecond U θ) _ (Real.sin θ) θ b c hχ
      (actual_chiAngle_derivative U θ) rfl hG
      (fun i j=>actual_zFirst_angle_derivative U (H i j) (F i j) Φ θ hχ)
      (fun i j=>actual_zSecond_angle_derivative U (H i j) θ hχ)
      hS₁ hS₂ (actual_manuscript_angle_shifted_pair U Φ F H f θ hf hχ)
      (actual_phase_secondZ_scaled U H θ hχ)

#print axioms actual_manuscript_angle_shifted_pair
#print axioms actual_signed_dual_source_pair_symmetry
#print axioms actual_manuscript_reference_stress_angle
end
end EMClassification.Tod3.StationaryTransform

