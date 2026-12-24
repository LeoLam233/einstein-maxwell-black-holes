import TOD2_REALIZATION_KN_ACTUAL_DYONIC_PENCIL_NATIVE_POLAR_READ_R5
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! The two exact physical BL angular pencils have literal C30R polar
fluxes 0 and 1. The primitive proof keeps the same native angular
velocities and includes a=0 without division by spin. -/
namespace EMClassification.KNConverse
open Set Filter Function MeasureTheory
open scoped ContDiff Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1850000

def knActualNativeUnitPolarFluxDensity
    (a r:ℝ) (m:Bool) (θ φ:ℝ) : ℝ :=
  let n:=originalSpherePoint θ φ
  let u:KNModelVelocity:=((0,0),originalSphereVelocity θ φ 1 0)
  let v:KNModelVelocity:=((0,0),originalSphereVelocity θ φ 0 1)
  if m then knNativeMagneticPencil a r n u v else knNativeElectricPencil a r n u v

theorem kn_actual_native_both_polar_pencils_have_exact_flux_primitives
    (a r:ℝ) (R:0<r) (θ φ:ℝ) :
    HasDerivAt (fun t=>r*a*(Real.sin t)^2/knNativeSigma a r (Real.cos t))
      (knActualNativeUnitPolarFluxDensity a r false θ φ) θ ∧
    HasDerivAt (fun t=>-(r^2+a^2)*Real.cos t/knNativeSigma a r (Real.cos t))
      (knActualNativeUnitPolarFluxDensity a r true θ φ) θ := by
  let S:=knNativeSigma a r (Real.cos θ)
  have S₀:0<S:=by unfold S knNativeSigma; exact add_pos_of_pos_of_nonneg (sq_pos_of_pos R) (by positivity)
  have d : HasDerivAt (fun t=>knNativeSigma a r (Real.cos t)) (a^2*(2*Real.cos θ*(-Real.sin θ))) θ:=
    by
      simpa only [knNativeSigma,Pi.pow_apply,show (2:ℕ)-1=1 by decide,pow_one,Nat.cast_ofNat] using
        (((Real.hasDerivAt_cos θ).pow 2).const_mul (a^2)).const_add (r^2)
  obtain ⟨A,B⟩:=kn_native_original_both_pencils_exact_polar_reads
    a r θ φ 0 0 1 0 0 0 0 1 S₀.ne'
  constructor
  · have H := (((Real.hasDerivAt_sin θ).pow 2).const_mul (r*a)).div d S₀.ne'
    apply H.congr_deriv
    unfold knActualNativeUnitPolarFluxDensity
    rw [ite_eq_right Bool.false_ne_true, A]
    simp
    have Z : r^2+a^2*(Real.cos θ)^2≠0:=S₀.ne'
    unfold knNativeSigma
    field_simp [Z]
    linear_combination (a^3*Real.sin θ*Real.cos θ)*(Real.sin_sq_add_cos_sq θ)
  · have H := ((Real.hasDerivAt_cos θ).const_mul (-(r^2+a^2))).div d S₀.ne'
    apply H.congr_deriv
    unfold knActualNativeUnitPolarFluxDensity
    rw [ite_eq_left rfl,B]
    simp
    have Z : r^2+a^2*(Real.cos θ)^2≠0:=S₀.ne'
    unfold knNativeSigma
    field_simp [Z]
    ring

theorem kn_actual_native_both_polar_pencils_descent_and_flux
    (a r:ℝ) (R:0<r) :
    (∀ (m:Bool) (θ φ:ℝ),knActualNativeUnitPolarFluxDensity a r m θ φ=
      knActualNativeUnitPolarFluxDensity a r m θ 0)∧
    (4*Real.pi)⁻¹*(∫ θ in (0:ℝ)..Real.pi,∫ φ in (0:ℝ)..2*Real.pi,
      knActualNativeUnitPolarFluxDensity a r false θ φ)=0∧
    (4*Real.pi)⁻¹*(∫ θ in (0:ℝ)..Real.pi,∫ φ in (0:ℝ)..2*Real.pi,
      knActualNativeUnitPolarFluxDensity a r true θ φ)=1 := by
  have H (m:Bool) (θ φ:ℝ):knActualNativeUnitPolarFluxDensity a r m θ φ=
      knActualNativeUnitPolarFluxDensity a r m θ 0:=by
    cases m
    · exact ((kn_actual_native_both_polar_pencils_have_exact_flux_primitives a r R θ φ).1).unique
        ((kn_actual_native_both_polar_pencils_have_exact_flux_primitives a r R θ 0).1)
    · exact ((kn_actual_native_both_polar_pencils_have_exact_flux_primitives a r R θ φ).2).unique
        ((kn_actual_native_both_polar_pencils_have_exact_flux_primitives a r R θ 0).2)
  have p (θ:ℝ):knNativeSigma a r (Real.cos θ)≠0:=
    (add_pos_of_pos_of_nonneg (sq_pos_of_pos R) (by positivity)).ne'
  have C (m:Bool) : Continuous (fun θ=>knActualNativeUnitPolarFluxDensity a r m θ 0):=by
    have A (θ:ℝ):knActualNativeUnitPolarFluxDensity a r false θ 0=
        ((r^2+a^2)*(2*a*r*Real.cos θ*Real.sin θ))/(knNativeSigma a r (Real.cos θ))^2:=by
      unfold knActualNativeUnitPolarFluxDensity
      rw [ite_eq_right Bool.false_ne_true,(kn_native_original_both_pencils_exact_polar_reads a r θ 0 0 0 1 0 0 0 0 1 (p θ)).1]
      ring
    have B (θ:ℝ):knActualNativeUnitPolarFluxDensity a r true θ 0=
        ((r^2+a^2)*((r^2-a^2*(Real.cos θ)^2)*Real.sin θ))/(knNativeSigma a r (Real.cos θ))^2:=by
      unfold knActualNativeUnitPolarFluxDensity
      rw [ite_eq_left rfl,(kn_native_original_both_pencils_exact_polar_reads a r θ 0 0 0 1 0 0 0 0 1 (p θ)).2]
      ring
    have D : Continuous (fun θ=>knNativeSigma a r (Real.cos θ)):=by unfold knNativeSigma; fun_prop
    cases m
    · simp_rw [A]
      exact (show Continuous (fun θ=>(r^2+a^2)*(2*a*r*Real.cos θ*Real.sin θ)) by fun_prop).div
        (D.pow 2) (fun θ=>pow_ne_zero 2 (p θ))
    · simp_rw [B]
      exact (show Continuous (fun θ=>(r^2+a^2)*((r^2-a^2*(Real.cos θ)^2)*Real.sin θ)) by fun_prop).div
        (D.pow 2) (fun θ=>pow_ne_zero 2 (p θ))
  refine ⟨H,?_,?_⟩
  · have I:=intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=(0:ℝ)) (b:=Real.pi)
      (fun x _=>(kn_actual_native_both_polar_pencils_have_exact_flux_primitives a r R x 0).1)
      ((C false).intervalIntegrable 0 Real.pi)
    have J : (∫ θ in (0:ℝ)..Real.pi,knActualNativeUnitPolarFluxDensity a r false θ 0)=0:=by
      simpa [Real.sin_pi,Real.sin_zero] using I
    simp_rw [H false,intervalIntegral.integral_const,sub_zero,smul_eq_mul,intervalIntegral.integral_const_mul,J,mul_zero]
  · have I:=intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=(0:ℝ)) (b:=Real.pi)
      (fun x _=>(kn_actual_native_both_polar_pencils_have_exact_flux_primitives a r R x 0).2)
      ((C true).intervalIntegrable 0 Real.pi)
    have A: r^2+a^2≠0:=(add_pos_of_pos_of_nonneg (sq_pos_of_pos R) (sq_nonneg _)).ne'
    have J : (∫ θ in (0:ℝ)..Real.pi,knActualNativeUnitPolarFluxDensity a r true θ 0)=2:=by
      rw [I]
      simp only [Real.cos_pi,Real.cos_zero,knNativeSigma,neg_one_sq,one_pow,mul_one]
      field_simp [A]
      ring
    simp_rw [H true,intervalIntegral.integral_const,sub_zero,smul_eq_mul,intervalIntegral.integral_const_mul,J]
    field_simp [Real.pi_ne_zero]
    norm_num

end
end EMClassification.KNConverse
#print axioms EMClassification.KNConverse.kn_actual_native_both_polar_pencils_have_exact_flux_primitives
#print axioms EMClassification.KNConverse.kn_actual_native_both_polar_pencils_descent_and_flux
