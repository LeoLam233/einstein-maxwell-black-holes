import integration_tod3.StationaryStressActualDerivative
import integration_tod3.StationaryRotationActualAngle
import integration_tod3.StationaryResidualTransport

/-! The actual angle derivative after the scalar complex phase,
before the real rank pullback. The phase trace is read from
D=|χ|², so its cancellation with the inverse metric is automatic. -/
namespace EMClassification.Tod3.StationaryTransform
open Filter
open scoped BigOperators Topology
noncomputable section

theorem actual_angle_conj_derivative (χ : ℝ→ℂ) (χdot : ℂ) (t : ℝ)
    (hχ : HasDerivAt χ χdot t) :
    HasDerivAt (fun t=>star (χ t)) (star χdot) t :=
  Complex.conjCLE.toContinuousLinearEquiv.hasFDerivAt.comp_hasDerivAt t hχ

def trueNormSqAngleDerivative (χ χdot : ℂ) : ℝ :=
  2*(χdot.re*χ.re+χdot.im*χ.im)

theorem actual_normSq_angle_Deriv (χ : ℝ→ℂ) (χdot : ℂ) (t : ℝ)
    (hχ : HasDerivAt χ χdot t) :
    HasDerivAt (fun t=>Complex.normSq (χ t)) (trueNormSqAngleDerivative (χ t) χdot) t := by
  have hR := (actual_real_deriv_projection χ t χdot hχ).mul
    (actual_real_deriv_projection χ t χdot hχ)
  have hI := (actual_imag_deriv_projection χ t χdot hχ).mul
    (actual_imag_deriv_projection χ t χdot hχ)
  rw [show (fun t=>Complex.normSq (χ t))=(fun t=>(χ t).re*(χ t).re+(χ t).im*(χ t).im) from
    funext (fun x=>Complex.normSq_apply _)]
  convert hR.add hI using 1
  unfold trueNormSqAngleDerivative
  ring

theorem actual_conjugate_phase_trace (χ χdot : ℂ) (hχ : χ≠0) :
    2*(star χdot/star χ).re=trueNormSqAngleDerivative χ χdot/Complex.normSq χ := by
  let β := star χdot/star χ
  let D := Complex.normSq χ
  let Ddot := trueNormSqAngleDerivative χ χdot
  have hbar : star χ≠0 := star_ne_zero.mpr hχ
  have hD : (D:ℂ)=star χ*χ := by
    apply Complex.ext
    · simp [D,Complex.normSq_apply,Complex.mul_re,Complex.conj_re,Complex.conj_im]
    · simp [D,Complex.mul_im,Complex.conj_re,Complex.conj_im]
      ring
  have hdD : (Ddot:ℂ)=star χdot*χ+star χ*χdot := by
    apply Complex.ext
    · simp [Ddot,trueNormSqAngleDerivative,Complex.mul_re,Complex.conj_re,Complex.conj_im]
      ring
    · simp [Ddot,Complex.add_im,Complex.mul_im,Complex.conj_re,Complex.conj_im]
      ring
  have E : (β+star β)*(D:ℂ)=(Ddot:ℂ) := by
    rw [hD,hdD]
    unfold β
    simp only [star_div₀,star_star]
    field_simp
  have hD0 : (D:ℂ)≠0 := by rw [hD]; exact mul_ne_zero hbar hχ
  have EE := congrArg Complex.re ((eq_div_iff hD0).mpr E)
  change (β+star β).re=((Ddot:ℂ)/(D:ℂ)).re at EE
  rw [←Complex.ofReal_div] at EE
  simp only [Complex.add_re,Complex.star_def,Complex.conj_re,Complex.ofReal_re] at EE
  change 2*β.re=Ddot/D
  linarith only [EE]

theorem actual_phase_field_angle_jet
    (χ : ℝ→ℂ) (Z : ℝ→Two) (χdot q : ℂ) (H : Two) (θ : ℝ) (hχ0 : χ θ≠0)
    (hχ : HasDerivAt χ χdot θ)
    (hZ : ∀ i j,HasDerivAt (fun t=>Z t i j) (q*H i j/(2*χ θ)) θ) (i j : Ix) :
    HasDerivAt (fun t=>scaleForm (star (χ t)) (Z t) i j)
      (addForms (scaleForm (star χdot/star (χ θ)) (scaleForm (star (χ θ)) (Z θ)))
        (scaleForm ((1/2 : ℝ):ℂ) (scaleForm q (scaleForm (star (χ θ)/χ θ) H))) i j) θ := by
  have hb := (actual_angle_conj_derivative χ χdot θ hχ).mul (hZ i j)
  have hVal : addForms (scaleForm (star χdot/star (χ θ)) (scaleForm (star (χ θ)) (Z θ)))
        (scaleForm ((1/2 : ℝ):ℂ) (scaleForm q (scaleForm (star (χ θ)/χ θ) H))) i j=
      star χdot*Z θ i j+star (χ θ)*(q*H i j/(2*χ θ)) := by
    unfold addForms scaleForm
    have hbar : star (χ θ)≠0 := star_ne_zero.mpr hχ0
    rw [←mul_assoc (star χdot/star (χ θ)) (star (χ θ)) (Z θ i j),div_mul_cancel₀ _ hbar]
    congr 1
    norm_num
    field_simp [hχ0]
  rw [hVal]
  exact hb

theorem actual_phase_secondZ_scaled
    (U : ℂ) (H : Two) (θ : ℝ) (hχ : chiAngle U θ≠0) :
    scaleForm (star (chiAngle U θ)) (fun i j=>secondZ U (cosAngle θ) (sinAngle θ) (H i j)) =
      scaleForm ((-Real.sin θ/2 : ℝ):ℂ) (scaleForm (star (chiAngle U θ)/chiAngle U θ) H) := by
  funext i j
  change star (chiAngle U θ)*secondZ U (cosAngle θ) (sinAngle θ) (H i j)=_
  rw [exact_auxiliary_secondZ U (cosAngle θ) (sinAngle θ) (H i j) hχ]
  unfold scaleForm
  change star (chiAngle U θ)*(-sinAngle θ*H i j/(2*chiAngle U θ))=_
  simp only [Complex.ofReal_div,Complex.ofReal_neg,Complex.ofReal_ofNat,sinAngle]
  field_simp [hχ]

theorem actual_angle_reference_stress
    (G : ℝ→RInv) (χ : ℝ→ℂ) (Z₁ Z₂ : ℝ→Two) (K H : Two)
    (χdot q₁ q₂ : ℂ) (σ a θ : ℝ) (b c : Ix) (hχ0 : χ θ≠0)
    (hχ : HasDerivAt χ χdot θ)
    (hσ : σ=trueNormSqAngleDerivative (χ θ) χdot/Complex.normSq (χ θ))
    (hG : ∀ i j,HasDerivAt (fun z=>G z i j) (-σ*G θ i j) θ)
    (hZ₁ : ∀ i j,HasDerivAt (fun t=>Z₁ t i j) (q₁*H i j/(2*χ θ)) θ)
    (hZ₂ : ∀ i j,HasDerivAt (fun t=>Z₂ t i j) (q₂*H i j/(2*χ θ)) θ)
    (hS₁ : sourcePair (G θ) (scaleForm q₁ (scaleForm (star (χ θ)/χ θ) H))
        (scaleForm (star (χ θ)) (Z₁ θ)) b c=
      sourcePair (G θ) (scaleForm (star (χ θ)) (Z₁ θ))
        (scaleForm q₁ (scaleForm (star (χ θ)/χ θ) H)) b c)
    (hS₂ : sourcePair (G θ) (scaleForm q₂ (scaleForm (star (χ θ)/χ θ) H))
        (scaleForm (star (χ θ)) (Z₂ θ)) b c=
      sourcePair (G θ) (scaleForm (star (χ θ)) (Z₂ θ))
        (scaleForm q₂ (scaleForm (star (χ θ)/χ θ) H)) b c)
    (hPair : addForms (scaleForm (star q₁) (scaleForm (star (χ θ)) (Z₁ θ)))
        (scaleForm (star q₂) (scaleForm (star (χ θ)) (Z₂ θ)))=scaleForm ((a/2 : ℝ):ℂ) K)
    (hZ₂read : scaleForm (star (χ θ)) (Z₂ θ)=
      scaleForm ((-a/2 : ℝ):ℂ) (scaleForm (star (χ θ)/χ θ) H)) :
    HasDerivAt (fun t=>sourcePair (G t) (scaleForm (star (χ t)) (Z₁ t)) (scaleForm (star (χ t)) (Z₁ t)) b c+
      sourcePair (G t) (scaleForm (star (χ t)) (Z₂ t)) (scaleForm (star (χ t)) (Z₂ t)) b c)
      (-sourcePair (G θ) K (scaleForm (star (χ θ)) (Z₂ θ)) b c) θ := by
  have hp := actual_conjugate_phase_trace (χ θ) χdot hχ0
  rw [←hσ] at hp
  exact actual_angle_stress_both_comoving G
    (fun t=>scaleForm (star (χ t)) (Z₁ t)) (fun t=>scaleForm (star (χ t)) (Z₂ t))
    (scaleForm (star (χ θ)/χ θ) H) K (star χdot/star (χ θ)) q₁ q₂ a σ θ b c hp hS₁ hS₂ hPair hZ₂read hG
    (actual_phase_field_angle_jet χ Z₁ χdot q₁ H θ hχ0 hχ hZ₁)
    (actual_phase_field_angle_jet χ Z₂ χdot q₂ H θ hχ0 hχ hZ₂)

#print axioms actual_normSq_angle_Deriv
#print axioms actual_conjugate_phase_trace
#print axioms actual_phase_field_angle_jet
#print axioms actual_angle_reference_stress
end
end EMClassification.Tod3.StationaryTransform

