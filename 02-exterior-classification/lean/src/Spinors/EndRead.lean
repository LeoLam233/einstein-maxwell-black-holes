import integration_tod3.SpinDiracRayAmplitude
import integration_tod3.SpinRegularization

/-! C30R L4962–4970. The limiting amplitude's denominator is fixed
by the same actual radial electric deviation; it is not a free fit. -/
namespace EMClassification.Tod3.SpinEnd

open Set Filter MeasureTheory
open scoped Topology
open EMClassification.Tod3.SpinRegularization

noncomputable section

def cylindricalB₀ (s₀ : ℝ) (E : ℝ→ℝ) : ℝ :=
  Real.exp (((∫ t in Ioi s₀,E t-1)-s₀)/2)

theorem cylindricalB₀_pos (s₀ : ℝ) (E : ℝ→ℝ) :
    0<cylindricalB₀ s₀ E := Real.exp_pos _

theorem radial_factor_read_at_infinity {s₀ : ℝ} {E : ℝ→ℝ}
    (Ec : Continuous E) (Edev : IntegrableOn (fun t => E t-1) (Ioi s₀)) :
    Tendsto (fun t => spinRayIntegratingFactor s₀ E t*Real.exp (-t/2))
      atTop (𝓝 (cylindricalB₀ s₀ E)) := by
  have FTC (t : ℝ) :
      (∫ l in s₀..t,E l)=(t-s₀)+(∫ l in s₀..t,E l-1) := by
    have h := intervalIntegral.integral_sub (μ:=volume)
      (Ec.intervalIntegrable s₀ t) (intervalIntegrable_const (c:=(1:ℝ)))
    simp only [intervalIntegral.integral_const,smul_eq_mul,mul_one] at h
    linarith only [h]
  have tt : Tendsto (fun t : ℝ => ∫ x in s₀..t,E x-1) atTop (𝓝 (∫ t in Ioi s₀,E t-1)) :=
    intervalIntegral_tendsto_integral_Ioi s₀ Edev tendsto_id
  have lim : Tendsto (fun t => Real.exp (((∫ x in s₀..t,E x-1)-s₀)/2))
      atTop (𝓝 (cylindricalB₀ s₀ E)) :=
    Real.continuous_exp.continuousAt.tendsto.comp ((tt.sub_const s₀).div_const 2)
  apply lim.congr
  intro t
  unfold spinRayIntegratingFactor
  rw [←Real.exp_add, FTC]
  apply congrArg Real.exp
  ring

theorem cylindricalB₀_uniform_bounds {s₀ M : ℝ} {E : ℝ→ℝ}
    (bill : (∫ t in Ioi s₀, |E t-1|)≤M) :
    Real.exp ((-M-s₀)/2)≤cylindricalB₀ s₀ E ∧ cylindricalB₀ s₀ E≤Real.exp ((M-s₀)/2) := by
  have bound : |∫ t in Ioi s₀,E t-1|≤M := by
    refine le_trans ?_ bill
    simpa only [Real.norm_eq_abs] using
      (norm_integral_le_integral_norm (μ:=volume.restrict (Ioi s₀)) (fun t : ℝ => E t-1))
  have h := abs_le.mp bound
  unfold cylindricalB₀
  exact ⟨Real.exp_le_exp.mpr (by linarith [h.1]),Real.exp_le_exp.mpr (by linarith [h.2])⟩

theorem actual_regularized_end_scaling (s L τ : ℝ) :
    f (L^2) τ*Real.exp (-s/2)=f ((L*Real.exp (-s))^2) (τ*Real.exp (-s)) := by
  have e : (Real.exp (-s/2))^4=(Real.exp (-s))^2 := by
    rw [show (4:ℕ)=2*2 by decide,pow_mul,show (Real.exp (-s/2))^2=Real.exp (-s) by
      rw [pow_two,←Real.exp_add]; apply congrArg Real.exp; ring]
  have Lq := source_f_fourth (τ:=τ) (sq_nonneg L)
  have Rq := source_f_fourth (τ:=τ*Real.exp (-s)) (sq_nonneg (L*Real.exp (-s)))
  have Eq : (f (L^2) τ*Real.exp (-s/2))^4 =
      (f ((L*Real.exp (-s))^2) (τ*Real.exp (-s)))^4 := by
    rw [mul_pow,Lq,e,Rq]
    ring
  have ln : 0≤f (L^2) τ*Real.exp (-s/2) := mul_nonneg (Real.sqrt_nonneg _) (Real.exp_nonneg _)
  have rn : 0≤f ((L*Real.exp (-s))^2) (τ*Real.exp (-s)) := Real.sqrt_nonneg _
  exact (pow_left_inj₀ ln rn (by decide)).1 Eq

theorem actual_cylindrical_amplitude {s₀ A : ℝ} {E amp τ : ℝ→ℝ}
    (Ec : Continuous E) (Edev : IntegrableOn (fun t => E t-1) (Ioi s₀))
    (F : Tendsto (fun t => amp t*Real.exp (-t)) atTop (𝓝 A))
    (T : Tendsto (fun t => τ t*Real.exp (-t)) atTop (𝓝 0)) :
    Tendsto (fun t => f ((amp t)^2) (τ t)/spinRayIntegratingFactor s₀ E t)
      atTop (𝓝 (f (A^2) 0/cylindricalB₀ s₀ E)) := by
  have ff : Tendsto (fun t => f ((amp t)^2) (τ t)*Real.exp (-t/2)) atTop
      (𝓝 (f (A^2) 0)) := by
    have LL := ((F.mul F).add (T.mul T)).sqrt.sqrt
    have L : Tendsto (fun t=>f ((amp t*Real.exp (-t))^2) (τ t*Real.exp (-t))) atTop (𝓝 (f (A^2) 0)) := by
      simpa only [←pow_two,f] using LL
    exact L.congr fun t => (actual_regularized_end_scaling t (amp t) (τ t)).symm
  have H := ff.div (radial_factor_read_at_infinity Ec Edev) (cylindricalB₀_pos s₀ E).ne'
  apply H.congr
  intro t
  change (f ((amp t)^2) (τ t)*Real.exp (-t/2))/(spinRayIntegratingFactor s₀ E t*Real.exp (-t/2)) = _
  exact mul_div_mul_right _ _ (Real.exp_pos _).ne'

#print axioms radial_factor_read_at_infinity
#print axioms cylindricalB₀_uniform_bounds
#print axioms actual_regularized_end_scaling
#print axioms actual_cylindrical_amplitude

end
end EMClassification.Tod3.SpinEnd
