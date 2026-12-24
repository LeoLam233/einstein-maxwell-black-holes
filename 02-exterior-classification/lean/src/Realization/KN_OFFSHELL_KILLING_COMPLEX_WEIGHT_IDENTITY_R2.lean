import TOD2_REALIZATION_KN_OFFSHELL_COMPLEX_ROOT_DATA_R3

/-! Traceless complex algebra behind the same true K_c=dT♭+i*dT♭.
Once the raw Dη curl is supplied, only U+Ubar=2rD is needed. -/
namespace EMClassification.KNConverse
noncomputable section
set_option autoImplicit false

theorem kn_original_true_Killing_complex_weight_identity
    (U V r q C X:ℂ) (h:2*r*(U*V)=U+V) :
    let P := U^2*(C+Complex.I*X)
    let Q := V^2*(C-Complex.I*X)
    2*(U*V)*C-(2*r-q^2)*(V*P+U*Q)=
      (((-2+2*q^2*V)*P+(-2+2*q^2*U)*Q)/2) := by
  let P := U^2*(C+Complex.I*X)
  let Q := V^2*(C-Complex.I*X)
  let L := U*(C+Complex.I*X)+V*(C-Complex.I*X)
  have R : V*P+U*Q=U*V*L := by unfold P Q L;ring
  change 2*(U*V)*C-(2*r-q^2)*(V*P+U*Q)=_
  rw [R]
  calc
    _=2*(U*V)*C-(2*r*(U*V))*L+q^2*(U*V)*L := by ring
    _=2*(U*V)*C-(U+V)*L+q^2*(U*V)*L := by rw [h]
    _=_ := by unfold L;ring

theorem kn_original_normalized_reciprocal_real_weight
    (r a x:ℝ) (h:0<r) :
    let U := knNormalizedComplexInv r a x
    2*(r:ℂ)*(U*star U)=U+star U := by
  let U := knNormalizedComplexInv r a x
  have W : U*star U=(Complex.normSq U:ℂ) := Complex.mul_conj U
  obtain ⟨Re,_,D,_⟩ := kn_offshell_original_inverse_and_density r a x h
  change 2*(r:ℂ)*(U*star U)=U+star U
  rw [W]
  have T : U.re=r*Complex.normSq U := by rw [show Complex.normSq U=knNormalizedDensity r a x from D];exact Re
  apply Complex.ext
  · simp only [Complex.mul_re,Complex.add_re,Complex.ofReal_re,Complex.ofReal_im,
      Complex.star_def,Complex.conj_re,Complex.re_ofNat,Complex.im_ofNat,mul_zero,sub_zero,T]
    ring
  · simp [Complex.mul_im,Complex.add_im]

end
end EMClassification.KNConverse
#print axioms EMClassification.KNConverse.kn_original_true_Killing_complex_weight_identity
#print axioms EMClassification.KNConverse.kn_original_normalized_reciprocal_real_weight
