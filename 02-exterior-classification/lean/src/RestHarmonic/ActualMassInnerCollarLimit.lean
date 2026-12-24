import integration_tod3.RecoveryActualGreenRadialAverage
import integration_tod3.RestActualLapseMassSmoothExhaustion

/-! The real inner collar contribution is read with its physical
area density and the original normal derivative of the lapse.
The radial derivative of the smooth cutoff has unit mass. Thus
bounded areas and the lapse traces make the actual shell error
small, independently of the width of a cylinder or face layer. -/
namespace EMClassification.Tod3.RestHarmonic
open Set Filter Metric MeasureTheory Function Recovery
open scoped Topology
noncomputable section
set_option autoImplicit false

def restMassPhysicalCollarSideFlux {Y : Type*} [MeasurableSpace Y] (μ : Measure Y)
    (ρ N D : ℝ→Y→ℝ) (r : ℝ) : ℝ :=
  ∫ y,ρ r y*(N r y*D r y) ∂μ

theorem rest_mass_actual_inner_physical_area_flux_bound
    {Y : Type*} [MeasurableSpace Y] (μ : Measure Y)
    (ρ N D : ℝ→Y→ℝ) (r A B C : ℝ) (B0 : 0≤B) (C0 : 0≤C)
    (rhoI : Integrable (ρ r) μ) (rho0 : ∀ y,0≤ρ r y)
    (rhoA : (∫ y,ρ r y ∂μ)≤A)
    (N0 : ∀ y,|N r y|≤B) (D0 : ∀ y,|D r y|≤C)
    (I : Integrable (fun y=>ρ r y*(N r y*D r y)) μ) :
    |restMassPhysicalCollarSideFlux μ ρ N D r|≤A*(B*C) := by
  have pt (y : Y) : |ρ r y*(N r y*D r y)|≤(B*C)*ρ r y := by
    rw [abs_mul,abs_mul,abs_of_nonneg (rho0 y),mul_comm (B*C)]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul (N0 y) (D0 y) (abs_nonneg _) B0) (rho0 y)
  have J : Integrable (fun y=>(B*C)*ρ r y) μ := rhoI.const_mul _
  unfold restMassPhysicalCollarSideFlux
  calc
    _≤∫ y,|ρ r y*(N r y*D r y)| ∂μ := by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
        (μ:=μ) (fun y=>ρ r y*(N r y*D r y))
    _≤∫ y,(B*C)*ρ r y ∂μ := integral_mono I.abs J pt
    _=(B*C)*(∫ y,ρ r y ∂μ) := integral_const_mul _ _
    _≤_ := (mul_le_mul_of_nonneg_left rhoA (mul_nonneg B0 C0)).trans_eq (mul_comm _ _)

theorem rest_mass_actual_inner_physical_smooth_shell_limit_zero
    {Y : Type*} [MeasurableSpace Y] (μ : Measure Y)
    (ρ N D : ℝ→Y→ℝ) (a b Nprice Dprice : ℕ→ℝ) (A : ℝ)
    (a0 : ∀ n,0<a n) (ab : ∀ n,a n<b n)
    (N0 : ∀ n,0≤Nprice n) (D0 : ∀ n,0≤Dprice n)
    (trace : Tendsto (fun n=>Nprice n*Dprice n) atTop (𝓝 0))
    (cont : ∀ n,ContinuousOn (restMassPhysicalCollarSideFlux μ ρ N D) (Icc (a n) (b n)))
    (rhoI : ∀ n r,r∈Icc (a n) (b n)→Integrable (ρ r) μ)
    (rho0 : ∀ r y,0≤ρ r y)
    (rhoA : ∀ n r,r∈Icc (a n) (b n)→ (∫ y,ρ r y ∂μ)≤A)
    (nB : ∀ n r,r∈Icc (a n) (b n)→∀ y,|N r y|≤Nprice n)
    (dB : ∀ n r,r∈Icc (a n) (b n)→∀ y,|D r y|≤Dprice n)
    (I : ∀ n r,r∈Icc (a n) (b n)→Integrable (fun y=>ρ r y*(N r y*D r y)) μ) :
    Tendsto (fun n=>actualMPRadialAverage (a n) (b n) (restMassPhysicalCollarSideFlux μ ρ N D))
      atTop (𝓝 0) := by
  have E := trace.const_mul A
  rw [mul_zero] at E
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero (fun _=>norm_nonneg _) (fun n=>?_) E
  rw [sub_zero,Real.norm_eq_abs]
  have P := actual_MP_radial_average_price (a n) (b n) (a0 n) (ab n)
    (restMassPhysicalCollarSideFlux μ ρ N D) 0 (A*(Nprice n*Dprice n)) (cont n)
    (fun r hr=>by
      rw [sub_zero]
      exact rest_mass_actual_inner_physical_area_flux_bound μ ρ N D r A (Nprice n) (Dprice n)
        (N0 n) (D0 n) (rhoI n r hr) (rho0 r) (rhoA n r hr) (nB n r hr) (dB n r hr) (I n r hr))
  rwa [sub_zero] at P

#print axioms rest_mass_actual_inner_physical_area_flux_bound
#print axioms rest_mass_actual_inner_physical_smooth_shell_limit_zero
end
end EMClassification.Tod3.RestHarmonic
