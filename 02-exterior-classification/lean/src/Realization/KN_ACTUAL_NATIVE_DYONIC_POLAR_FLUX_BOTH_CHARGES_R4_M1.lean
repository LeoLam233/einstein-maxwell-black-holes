
import TOD2_REALIZATION_KN_ACTUAL_LITERAL_POLAR_PENCIL_FLUX_R7
import TOD2_REALIZATION_KN_ACTUAL_BL_NATIVE_FARADAY_SMOOTH

/-! The oriented dyonic flux on the literal full sphere is read from
the same two original pencil components. The sign of the star is fixed. -/
namespace EMClassification.KNConverse
open Set MeasureTheory
open scoped ContDiff Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1660000

def knActualNativeDyonicPolarDensity (a r Qe Qm θ φ:ℝ) : ℝ :=
  Qe*knActualNativeUnitPolarFluxDensity a r false θ φ+
    Qm*knActualNativeUnitPolarFluxDensity a r true θ φ

theorem kn_actual_same_native_dyonic_polar_density_flux
    (a r Qe Qm:ℝ) (R:0<r) :
    (4*Real.pi)⁻¹*(∫ θ in (0:ℝ)..Real.pi,∫ φ in (0:ℝ)..2*Real.pi,
      knActualNativeDyonicPolarDensity a r Qe Qm θ φ)=Qm := by
  let S:=fun θ=>knNativeSigma a r (Real.cos θ)
  have nn (θ:ℝ):S θ≠0:=
    (add_pos_of_pos_of_nonneg (sq_pos_of_pos R)
      (mul_nonneg (sq_nonneg _) (sq_nonneg _))).ne'
  have Sc : Continuous S:=by unfold S knNativeSigma;fun_prop
  have E (θ:ℝ):knActualNativeUnitPolarFluxDensity a r false θ 0=
      ((r^2+a^2)*(2*a*r*Real.cos θ*Real.sin θ))/(S θ)^2:=by
    unfold knActualNativeUnitPolarFluxDensity
    rw [ite_eq_right Bool.false_ne_true,(kn_native_original_both_pencils_exact_polar_reads a r θ 0 0 0 1 0 0 0 0 1 (nn θ)).1]
    dsimp only [S]
    ring
  have B (θ:ℝ):knActualNativeUnitPolarFluxDensity a r true θ 0=
      ((r^2+a^2)*((r^2-a^2*(Real.cos θ)^2)*Real.sin θ))/(S θ)^2:=by
    unfold knActualNativeUnitPolarFluxDensity
    rw [ite_eq_left rfl,(kn_native_original_both_pencils_exact_polar_reads a r θ 0 0 0 1 0 0 0 0 1 (nn θ)).2]
    dsimp only [S]
    ring
  have EC : Continuous (fun θ=>knActualNativeUnitPolarFluxDensity a r false θ 0):=by
    simp_rw [E]
    exact (show Continuous (fun θ=>(r^2+a^2)*(2*a*r*Real.cos θ*Real.sin θ)) by fun_prop).div
      (Sc.pow 2) (fun θ=>pow_ne_zero 2 (nn θ))
  have BC : Continuous (fun θ=>knActualNativeUnitPolarFluxDensity a r true θ 0):=by
    simp_rw [B]
    exact (show Continuous (fun θ=>(r^2+a^2)*((r^2-a^2*(Real.cos θ)^2)*Real.sin θ)) by fun_prop).div
      (Sc.pow 2) (fun θ=>pow_ne_zero 2 (nn θ))
  obtain ⟨h,Z,O⟩:=kn_actual_native_both_polar_pencils_descent_and_flux a r R
  simp_rw [h false,h true,intervalIntegral.integral_const,sub_zero,smul_eq_mul] at Z O
  unfold knActualNativeDyonicPolarDensity
  simp_rw [h false,h true,intervalIntegral.integral_const,sub_zero,smul_eq_mul]
  have J (θ:ℝ):(2*Real.pi)*(Qe*knActualNativeUnitPolarFluxDensity a r false θ 0+
      Qm*knActualNativeUnitPolarFluxDensity a r true θ 0)=
      Qe*((2*Real.pi)*knActualNativeUnitPolarFluxDensity a r false θ 0)+
      Qm*((2*Real.pi)*knActualNativeUnitPolarFluxDensity a r true θ 0):=by ring
  simp_rw [J]
  rw [intervalIntegral.integral_add (((EC.const_mul (2*Real.pi)).const_mul Qe).intervalIntegrable 0 Real.pi)
    (((BC.const_mul (2*Real.pi)).const_mul Qm).intervalIntegrable 0 Real.pi)]
  simp only [intervalIntegral.integral_const_mul] at Z O ⊢
  linear_combination Qe * Z + Qm * O

end
end EMClassification.KNConverse
#print axioms EMClassification.KNConverse.kn_actual_same_native_dyonic_polar_density_flux
