import integration_tod3.StationaryRotationCoefficients

/-! §5 shifted-Killing linear combination before the common
pointwise pullback. This is valid at a=0 and f=0. -/
namespace EMClassification.Tod3.StationaryTransform
noncomputable section

theorem actual_shifted_killing_slots
    (U Φ F H : ℂ) (s a f : ℝ) (hf : f=1-2*U.re+Complex.normSq Φ)
    (hχ : denominator U (s:ℂ)≠0) :
    let χ := denominator U (s:ℂ)
    let Z₁ := F-Φ/χ*((s-1:ℝ):ℂ)/2*H
    let Z₂ := -(a:ℂ)*H/(2*χ)
    let q₁ := (a:ℂ)*Φ/χ
    let q₂ := 1-(1+(s:ℂ))/χ
    2*(star q₁*(star χ*Z₁)+star q₂*(star χ*Z₂)) =
      (a:ℂ)*(H+2*star Φ*F-2*(f:ℂ)*rotatedG U (s:ℂ) H) := by
  let χ : ℂ := denominator U (s:ℂ)
  have hbar : star χ≠0 := star_ne_zero.mpr hχ
  have hnorm : Φ*star Φ=(Complex.normSq Φ:ℂ) := by
    apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im,Complex.normSq_apply,mul_comm]
  have he : (1+(s:ℂ))-star χ+(1-(s:ℂ))*(Φ*star Φ) =
      χ+(1-(s:ℂ))*(f:ℂ) := by
    rw [hnorm]
    exact normalized_shifted_killing_coefficient U Φ hf
  dsimp only
  change 2*(star ((a:ℂ)*Φ/χ)*(star χ*(F-Φ/χ*((s-1:ℝ):ℂ)/2*H))+
      star (1-(1+(s:ℂ))/χ)*(star χ*(-(a:ℂ)*H/(2*χ)))) = _
  simp only [star_div₀,star_mul,star_sub,star_add,star_one,Complex.star_def,
    Complex.conj_ofReal,rotatedG,Complex.ofReal_sub,Complex.ofReal_one]
  change 2*((star Φ*(a:ℂ)/(star χ))*(star χ*(F-Φ/χ*((s:ℂ)-1)/2*H))+
      (1-(1+(s:ℂ))/(star χ))*(star χ*(-(a:ℂ)*H/(2*χ)))) =
    (a:ℂ)*(H+2*star Φ*F-2*(f:ℂ)*(((s:ℂ)-1)*H/(2*χ)))
  have hχ' : χ≠0 := hχ
  have lhs : 2*((star Φ*(a:ℂ)/(star χ))*(star χ*(F-Φ/χ*((s:ℂ)-1)/2*H))+
      (1-(1+(s:ℂ))/(star χ))*(star χ*(-(a:ℂ)*H/(2*χ)))) =
    2*(a:ℂ)*star Φ*F+((a:ℂ)*H/χ)*((1+(s:ℂ))-star χ+(1-(s:ℂ))*(Φ*star Φ)) := by
    field_simp [hχ',hbar]
    ring
  rw [lhs,he]
  field_simp [hχ']
  ring

#print axioms actual_shifted_killing_slots
end
end EMClassification.Tod3.StationaryTransform

