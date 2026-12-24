import TOD2_REALIZATION_KN_SIGNED_PHYSICAL_COLLAR_R9

/-! The same actual signed collar has an oriented temporal covector
and a bounded crossing vector on a fixed annulus straddling the root.
The angular cancellation is made before taking the polar-axis limit. -/
namespace EMClassification.KNConverse
noncomputable section
set_option autoImplicit false

def actualKNHorizonIncomingTimeNormSq
    (P:Parameters) (r s:ℝ) : ℝ :=
  (-2*radialA P r+radialDelta P r+P.spin^2*s)/sigma P r s

theorem kn_actual_corotating_covector_norm_off_axis
    (P:Parameters) (ε r s:ℝ) (e:ε^2=1) (_hs:0<s)
    (sn:sigma P r s≠0) :
    -- Coordinates in the coframe (eta,dr,xi) of the covector dw-epsilon dr.
    2*ε*(radialA P r/sigma P r s)*(-ε)
      +radialDelta P r/sigma P r s*(-ε)^2
      +sigma P r s/s*(P.spin*s/sigma P r s)^2 =
      actualKNHorizonIncomingTimeNormSq P r s := by
  unfold actualKNHorizonIncomingTimeNormSq
  rw [neg_sq,e,mul_one]
  calc
    _ = (-2*radialA P r*ε^2+radialDelta P r+P.spin^2*s)/sigma P r s := by
      field_simp [sn,_hs.ne']
    _ = _ := by rw [e,mul_one]

theorem kn_actual_signed_crossing_exact_on_both_sides
    (P:Parameters) (ε r s:ℝ) (e:ε^2=1)
    (r0:0<r) (hs₁:s≤1) :
    signedCollarSquare P ε r s 1 (-ε) 0 (P.spin/radialA P r) =
      -(radialDelta P r+2*radialA P r)*sigma P r s/(radialA P r)^2 := by
  have A0 : 0<radialA P r := by unfold radialA;positivity
  have S0 : 0<sigma P r s := by
    unfold sigma radialA
    nlinarith only [sq_pos_of_pos r0,mul_nonneg (sq_nonneg P.spin) (sub_nonneg.mpr hs₁)]
  have a : 1-P.spin*s*(P.spin/radialA P r)=sigma P r s/radialA P r := by
    unfold sigma
    field_simp [A0.ne']
  have b : radialA P r*(P.spin/radialA P r)-P.spin*1=0 := by field_simp [A0.ne'];ring
  unfold signedCollarSquare
  rw [a,b]
  simp only [zero_pow (by decide : (2:ℕ)≠0),mul_zero,add_zero]
  have c : 2*ε*(sigma P r s/radialA P r)*(-ε)= -2*(sigma P r s/radialA P r)*ε^2 := by ring
  rw [c,e,mul_one]
  field_simp [A0.ne',S0.ne']
  ring

theorem kn_actual_angular_uniform_two_sided_temporal_collar
    (P:Parameters) (ε r s:ℝ) (e:ε^2=1) (r0:3*P.M/4<r) (hs₁:s≤1) :
    actualKNHorizonIncomingTimeNormSq P r s<0 ∧
    signedCollarSquare P ε r s 1 (-ε) 0 (P.spin/radialA P r)<0 ∧
    0<1-ε*(-ε) := by
  have rp : 0<r := by linarith only [P.mass_pos,r0]
  have S0 : 0<sigma P r s := by
    unfold sigma radialA
    nlinarith only [sq_pos_of_pos rp,mul_nonneg (sq_nonneg P.spin) (sub_nonneg.mpr hs₁)]
  have A0 : 0<radialA P r := by unfold radialA;positivity
  have E : -2*radialA P r+radialDelta P r+P.spin^2*s<0 := by
    unfold radialDelta radialA
    have B : 0 < 2*P.M*r-P.M^2 := by nlinarith only [mul_pos P.mass_pos (show 0<2*r-P.M by linarith only [r0,P.mass_pos])]
    nlinarith only [sq_nonneg r,mul_nonneg (sq_nonneg P.spin) (sub_nonneg.mpr hs₁),P.subextreme,sq_nonneg P.spin,B]
  have D : 0<radialDelta P r+2*radialA P r := by
    unfold radialDelta radialA
    have B : 0<3*r-2*P.M := by linarith only [r0,P.mass_pos]
    nlinarith only [mul_pos rp B,sq_nonneg P.spin,sq_nonneg P.charge]
  refine ⟨div_neg_of_neg_of_pos E S0,?_,?_⟩
  · rw [kn_actual_signed_crossing_exact_on_both_sides P ε r s e rp hs₁]
    exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_lt_zero.mpr D) S0) (sq_pos_of_pos A0)
  · nlinarith only [e]

end
end EMClassification.KNConverse
#print axioms EMClassification.KNConverse.kn_actual_corotating_covector_norm_off_axis
#print axioms EMClassification.KNConverse.kn_actual_signed_crossing_exact_on_both_sides
#print axioms EMClassification.KNConverse.kn_actual_angular_uniform_two_sided_temporal_collar
