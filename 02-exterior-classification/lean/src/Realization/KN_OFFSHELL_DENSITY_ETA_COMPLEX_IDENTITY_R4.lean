import TOD2_REALIZATION_KN_OFFSHELL_COMPLEX_ROOT_DATA_R3

/-! Pure slot identity underlying d(Dη)=-2 Re(Ubar P).
The sign of the positive q=-cosθ axis is explicit. -/
namespace EMClassification.KNConverse
noncomputable section
set_option autoImplicit false

theorem kn_original_density_eta_complex_slot_identity
    (U V D a x Sg r₁ r₂ q₁ q₂ e₁ e₂ p₁ p₂:ℂ)
    (rel:Complex.I*(U-V)*Sg=2*a*x) :
    let C := r₁*e₂-r₂*e₁
    let X := q₁*(Sg*p₂-a*e₂)-q₂*(Sg*p₁-a*e₁)
    let Y₁ := -D*(U*(r₁-Complex.I*a*q₁)+V*(r₁+Complex.I*a*q₁))*e₂+
      D*(-2*a*x*q₁*p₂)
    let Y₂ := -D*(U*(r₂-Complex.I*a*q₂)+V*(r₂+Complex.I*a*q₂))*e₁+
      D*(-2*a*x*q₂*p₁)
    Y₁-Y₂= -D*(U*(C+Complex.I*X)+V*(C-Complex.I*X)) := by
  dsimp only
  linear_combination (D*(q₁*p₂-q₂*p₁))*rel

theorem kn_original_imaginary_reciprocal_sigma_identity
    (r a x:ℝ) (r0:0<r) :
    let U := knNormalizedComplexInv r a x
    Complex.I*(U-star U)*Complex.ofReal (r^2+a^2*x^2)=Complex.ofReal (2*a*x) := by
  dsimp only
  obtain ⟨_,J,_,_⟩ := kn_offshell_original_inverse_and_density r a x r0
  have h : r^2+a^2*x^2≠0 := (by positivity : 0<r^2+a^2*x^2).ne'
  let u := knNormalizedComplexInv r a x
  let s : ℝ := r^2+a^2*x^2
  have Re : (Complex.ofReal s).re=s := Complex.ofReal_re s
  have Im : (Complex.ofReal s).im=0 := Complex.ofReal_im s
  have Ji : u.im=-a*x*s⁻¹ := J
  change Complex.I*(u-star u)*Complex.ofReal s=Complex.ofReal (2*a*x)
  apply Complex.ext
  · rw [Complex.mul_re,Re,Im,Complex.mul_re,Complex.sub_im]
    simp only [Complex.I_re,Complex.I_im,zero_mul,mul_zero,one_mul,zero_sub,sub_zero,
      Complex.star_def,Complex.conj_im,Complex.ofReal_re,Ji]
    have sn : s≠0 := h
    field_simp [sn]
    ring
  · rw [Complex.mul_im,Re,Im,Complex.mul_im,Complex.sub_re]
    simp

end
end EMClassification.KNConverse
#print axioms EMClassification.KNConverse.kn_original_density_eta_complex_slot_identity
#print axioms EMClassification.KNConverse.kn_original_imaginary_reciprocal_sigma_identity
