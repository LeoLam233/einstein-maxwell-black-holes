import TOD2_REALIZATION_KN_ORIGINAL_BL_OPTICAL_PRICE_R5

/-! C30R §9.1 actual asymptotic coefficients in the compact
variable q=1/r. The leading ADM mass and rotating shift are
peeled off before any derivative estimate. -/
namespace EMClassification.KNConverse
noncomputable section
set_option autoImplicit false

def compactDelta (P:Parameters) (q:ℝ) : ℝ :=
  1-2*P.M*q+(P.spin^2+P.charge^2)*q^2
def compactA (P:Parameters) (q:ℝ) : ℝ := 1+P.spin^2*q^2
def compactSigma (P:Parameters) (q s:ℝ) : ℝ := 1+P.spin^2*(1-s)*q^2
def compactB (P:Parameters) (q s:ℝ) : ℝ :=
  compactA P q ^ 2-P.spin^2*s*q^2*compactDelta P q
def actualBLAngularShift (P:Parameters) (r s:ℝ) : ℝ :=
  -P.spin*(2*P.M*r-P.charge^2)/azimuthB P r s

theorem kn_actual_BL_compact_normalized_coefficients (P:Parameters) (q s:ℝ) (q0:q≠0) :
    q^2*radialA P (q⁻¹)=compactA P q ∧ q^2*radialDelta P (q⁻¹)=compactDelta P q ∧
    q^2*sigma P (q⁻¹) s=compactSigma P q s ∧ q^4*azimuthB P (q⁻¹) s=compactB P q s := by
  simp only [radialA,radialDelta,sigma,azimuthB,compactA,compactDelta,compactSigma,compactB]
  refine ⟨?_,?_,?_,?_⟩ <;> field_simp [q0] <;> ring

theorem kn_actual_BL_mass_monopole_exact_remainder
    (P:Parameters) (q s:ℝ) (q0:q≠0) (d0:compactDelta P q≠0) :
    sigma P (q⁻¹) s/radialDelta P (q⁻¹)=
      1+2*P.M*q+q^2*((P.spin^2*(1-s)-(P.spin^2+P.charge^2)+4*P.M^2-
        2*P.M*(P.spin^2+P.charge^2)*q)/compactDelta P q) := by
  have h := kn_actual_BL_compact_normalized_coefficients P q s q0
  calc
    _=compactSigma P q s/compactDelta P q := by
      rw [←h.2.2.1,←h.2.1,mul_div_mul_left _ _ (pow_ne_zero 2 q0)]
    _=_ := by unfold compactSigma;field_simp [d0];unfold compactDelta;ring

theorem kn_actual_BL_rotation_monopole_exact_remainder
    (P:Parameters) (q s:ℝ) (q0:q≠0) (d0:compactB P q s≠0) :
    actualBLAngularShift P (q⁻¹) s=
      -2*P.M*P.spin*q^3+
        q^4*(P.spin*(P.charge^2+2*P.M*q*(2*P.spin^2+P.spin^4*q^2-
          P.spin^2*s*compactDelta P q))/compactB P q s) := by
  obtain ⟨_,_,_,B⟩ := kn_actual_BL_compact_normalized_coefficients P q s q0
  have e : azimuthB P (q⁻¹) s=compactB P q s/q^4 := by
    rw [←B,mul_div_cancel_left₀ _ (pow_ne_zero 4 q0)]
  unfold actualBLAngularShift
  rw [e]
  field_simp [q0,d0]
  unfold compactB compactA
  ring

theorem kn_actual_BL_compact_physical_denominators_at_infinity (P:Parameters) (s:ℝ) :
    compactDelta P 0=1 ∧ compactSigma P 0 s=1 ∧ compactB P 0 s=1 := by
  norm_num [compactDelta,compactSigma,compactB,compactA]

end
end EMClassification.KNConverse
#print axioms EMClassification.KNConverse.kn_actual_BL_mass_monopole_exact_remainder
#print axioms EMClassification.KNConverse.kn_actual_BL_rotation_monopole_exact_remainder
#print axioms EMClassification.KNConverse.kn_actual_BL_compact_physical_denominators_at_infinity
