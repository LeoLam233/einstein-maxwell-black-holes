
import integration_tod3.StationaryActualAngleOperands
import integration_tod3.StationaryActualRegisteredMaxwellBoth
import C30RSeatHorizontalContactPressure

namespace EMClassification.Tod4
open Tod3.StationaryTransform
noncomputable section
set_option autoImplicit false

/-- The scalar m that appears in the physical curvature is identically
the one in the gap m²−N², not only a function with the same endpoint
limit. Both physical scalar potentials are retained with their true
normalization and the original real shift in the second one. -/
theorem c30rTod5_the_same_ernst_coefficients_pay_the_real_contact_mass_and_the_shifted_killing_length
    (U Φ : ℂ) (s : ℝ) (hs : s ∈ Set.Icc (0:ℝ) 1)
    (χ0 : chiAngle U (Real.arccos s)≠0) :
    let t := Real.arccos s
    let a := Real.sqrt (1-s^2)
    let χ := chiAngle U t
    let D := Complex.normSq χ
    let f := 1-2*U.re+Complex.normSq Φ
    let ell := (1-s)/(1+s)
    let p := writtenAngleQFirst U Φ t
    let A := writtenAngleQSecond U t
    (1-A.re-Complex.normSq p/2=(1+s)^2*(1-ell*f)/(2*D)) ∧
    (Complex.normSq A+Complex.normSq p-1=a^2*f/D) ∧
    (p=(a:ℂ)*Φ/χ) ∧
    A=(a:ℂ)*(-(a:ℂ)*(1-U)/χ)-(s:ℂ) := by
  intro t a χ D f ell p A
  have ct : Real.cos t=s := Real.cos_arccos (by linarith only [hs.1]) hs.2
  have at0 : 0≤1-s^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hs.2) (show 0≤1+s by linarith only [hs.1])]
  have aa : a^2=1-s^2 := Real.sq_sqrt at0
  have sinEQ : Real.sin t=a := by
    have ss : (Real.sin t)^2=1-s^2 := by
      have h := Real.sin_sq_add_cos_sq t
      rw [ct] at h
      linarith
    change _ = Real.sqrt (1-s^2)
    rw [←ss,Real.sqrt_sq (Real.sin_nonneg_of_nonneg_of_le_pi
      (Real.arccos_nonneg _) (Real.arccos_le_pi _))]
  have pc : p=(a:ℂ)*Φ/χ := by
    change ((Real.sin t:ℝ):ℂ)*Φ/χ=_
    rw [sinEQ]
  have ac : A=1-(1+(s:ℂ))/χ := by
    change 1-(1+((Real.cos t:ℝ):ℂ))/χ=_
    rw [ct]
  have ch : χ=U+(s:ℂ)*(1-U) := by
    change U+((Real.cos t:ℝ):ℂ)*(1-U)=_
    rw [ct]
  have chR : χ.re=s+(1-s)*U.re := by
    rw [ch]
    simp only [Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
      zero_mul,sub_zero,Complex.sub_re,Complex.one_re]
    ring
  have d0 : D≠0 := (Complex.normSq_pos.mpr χ0).ne'
  have d2 : D=χ.re^2+χ.im^2 := by unfold D; rw [Complex.normSq_apply]; ring
  have cD : (D:ℂ)=star χ*χ := actual_normSq_real_denominator χ
  have iχ : χ⁻¹ = star χ/(D:ℂ) := by
    apply (eq_div_iff (Complex.ofReal_ne_zero.mpr d0)).2
    rw [cD]
    calc
      _ = (χ⁻¹*χ)*star χ := by ring
      _ = _ := by rw [inv_mul_cancel₀ χ0,one_mul]
  have qC : (1+(s:ℂ))/χ=(((1+s)/D:ℝ):ℂ) * star χ := by
    rw [div_eq_mul_inv,iχ]
    simp only [Complex.ofReal_div,Complex.ofReal_add,Complex.ofReal_one]
    ring
  have Ar : A.re=1-(1+s)*χ.re/D := by
    rw [ac,qC]
    simp only [Complex.sub_re,Complex.one_re,Complex.mul_re,
      Complex.ofReal_re,Complex.ofReal_im,Complex.star_def,Complex.conj_re,zero_mul,sub_zero]
    ring
  have Ai : A.im=(1+s)*χ.im/D := by
    rw [ac,qC]
    simp only [Complex.sub_im,Complex.one_im,Complex.mul_im,
      Complex.ofReal_re,Complex.ofReal_im,Complex.star_def,Complex.conj_im,mul_zero,zero_mul,add_zero,zero_add,zero_sub]
    ring
  have p2 : Complex.normSq p=a^2*Complex.normSq Φ/D := by
    rw [pc,map_div₀,map_mul]
    have h : Complex.normSq (a:ℂ)=a^2 := by
      rw [Complex.normSq_apply]
      simp only [Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero]
      ring
    rw [h]
  have A2 : Complex.normSq A-1=((1+s)^2-2*(1+s)*χ.re)/D := by
    rw [Complex.normSq_apply,Ar,Ai]
    field_simp [d0]
    rw [d2]
    ring
  have e0 : 1+s≠0 := by linarith only [hs.1]
  have mass : 1-A.re-Complex.normSq p/2=(1+s)^2*(1-ell*f)/(2*D) := by
    rw [Ar,p2,aa,chR]
    unfold ell f
    field_simp [d0,e0]
    ring
  have length : Complex.normSq A+Complex.normSq p-1=a^2*f/D := by
    have compact : Complex.normSq A+Complex.normSq p-1=(Complex.normSq A-1)+Complex.normSq p := by ring
    rw [compact,A2,p2,chR,aa]
    unfold f
    field_simp [d0]
    ring
  have ca : ((a:ℂ)^2) = 1-(s:ℂ)^2 := by exact_mod_cast aa
  have aux : A=(a:ℂ)*(-(a:ℂ)*(1-U)/χ)-(s:ℂ) := by
    rw [ac]
    apply mul_right_cancel₀ χ0
    calc
      _ = χ-(1+(s:ℂ)) := by rw [sub_mul,one_mul,div_mul_cancel₀ _ χ0]
      _ = (a:ℂ)^2*(U-1)-(s:ℂ)*χ := by rw [ch,ca]; ring
      _ = _ := by rw [sub_mul,mul_assoc (a:ℂ),div_mul_cancel₀ _ χ0]; ring
  exact ⟨mass,length,pc,aux⟩

#print axioms c30rTod5_the_same_ernst_coefficients_pay_the_real_contact_mass_and_the_shifted_killing_length
end
end EMClassification.Tod4
