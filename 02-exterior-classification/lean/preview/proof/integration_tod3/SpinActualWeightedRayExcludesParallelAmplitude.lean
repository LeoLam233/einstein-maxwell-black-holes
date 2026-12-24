import integration_tod3.SpinActualParallelScalarConnected
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-! Once the compact tests recover the exact smooth amplitude
equation, the original weighted norm excludes a nonzero solution
directly on even one genuine far ray. This bypass is only for
the smooth annihilator; the growing comparison retains Rellich. -/
namespace EMClassification.Tod3.SpinEnd
open Set Filter Function MeasureTheory SpinClifford
open scoped Topology ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3500000

theorem actual_weighted_parallel_amplitude_zero_on_far_ray
    (s₀ : ℝ) (U E : ℝ→ℝ)
    (Ec : Continuous E) (en : ∀ t∈Ici s₀,1/2≤E t)
    (up : 0≤U s₀)
    (du : ∀ t∈Ici s₀,HasDerivAt U (2*E t*U t) t)
    (weighted : IntegrableOn (fun t=>(1+t)⁻¹^2*U t) (Ici s₀)) :
    U s₀=0 := by
  by_contra hs
  have A : 0<U s₀ := lt_of_le_of_ne up (Ne.symm hs)
  let L := max (1:ℝ) (2*s₀)
  have l₁ : 1≤L := le_max_left _ _
  have l₂ : s₀≤L := by
    have h := le_max_right (1:ℝ) (2*s₀)
    by_cases X : 0≤s₀
    · linarith only [h,X]
    · linarith only [l₁,lt_of_not_ge X]
  have P (s : ℝ) (hs : s∈Ici L) : U s₀*Real.exp (s-s₀)≤U s := by
    have S : s₀≤s := l₂.trans hs
    have ip (t : ℝ) (ht : t∈uIcc s₀ s) : t∈Ici s₀ := by
      rw [uIcc_of_le S] at ht
      exact ht.1
    have Q := actual_parallel_scalar_path_interval (continuous_const.mul Ec) (fun t ht=>du t (ip t ht))
    have Eint : s-s₀≤∫ t in s₀..s,2*E t := by
      rw [intervalIntegral.integral_of_le S]
      have f : IntegrableOn (fun t=>(2:ℝ)*E t) (Ioc s₀ s) :=
        ((continuous_const.mul Ec).intervalIntegrable s₀ s).1
      have z : IntegrableOn (fun _ : ℝ=>(1:ℝ)) (Ioc s₀ s) :=
        (intervalIntegrable_const (c:=(1:ℝ))).1
      have q := setIntegral_mono_on z f measurableSet_Ioc (fun t ht=>by nlinarith only [en t ht.1.le])
      simpa [setIntegral_const,measureReal_def,Real.volume_Ioc,ENNReal.toReal_ofReal,sub_nonneg.mpr S] using q
    rw [Q]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr Eint) A.le
  have cost (s : ℝ) (hs : s∈Ici L) : U s₀/16≤(1+s)⁻¹^2*U s := by
    have S : 1≤s := l₁.trans hs
    have S₂ : 2*s₀≤s := (le_max_right _ _).trans hs
    have H : 0<1+s := by linarith only [S]
    have e : (1+s)/4≤Real.exp ((s-s₀)/2) :=
      (show (1+s)/4≤(s-s₀)/2+1 by linarith only [S₂]).trans (Real.add_one_le_exp _)
    have p := pow_le_pow_left₀ (by positivity : 0≤(1+s)/4) e 2
    have e₂ : (Real.exp ((s-s₀)/2))^2=Real.exp (s-s₀) := by
      rw [pow_two,←Real.exp_add]
      congr 1
      ring
    rw [e₂] at p
    have G := (mul_le_mul_of_nonneg_left p A.le).trans (P s hs)
    rw [inv_pow,inv_mul_eq_div]
    apply (le_div_iff₀ (sq_pos_of_pos H)).2
    exact (show U s₀/16*(1+s)^2=U s₀*((1+s)/4)^2 by ring).le.trans G
  let ν := (volume : Measure ℝ).restrict (Ici L)
  have Wi : Integrable (fun t=>(1+t)⁻¹^2*U t) ν :=
    weighted.mono_set (fun _ h=>l₂.trans h)
  have H : Integrable (fun _ : ℝ=>U s₀/16) ν := by
    apply Wi.mono' aestronglyMeasurable_const
    filter_upwards [ae_restrict_mem (μ:=(volume : Measure ℝ)) measurableSet_Ici] with s h
    rw [Real.norm_of_nonneg (by positivity : 0≤U s₀/16)]
    exact cost s h
  have abs : U s₀/16≠0 := (div_pos A (by norm_num)).ne'
  let _ : IsFiniteMeasure ν := (integrable_const_iff.mp H).resolve_left abs
  have f : ν univ<⊤ := measure_lt_top ν _
  change (volume : Measure ℝ).restrict (Ici L) univ<⊤ at f
  rw [Measure.restrict_apply_univ,Real.volume_Ici] at f
  exact (lt_irrefl _ f)

theorem actual_weighted_parallel_amplitude_zero_on_one_true_cylindrical_ray
    {Y : Type*} [MeasurableSpace Y] (μ : Measure Y) [SFinite μ]
    (nonzero : μ Set.univ≠0) (s₀ : ℝ) (U E : Y→ℝ→ℝ)
    (Ec : ∀ a,Continuous (E a)) (en : ∀ a t,t∈Ici s₀→1/2≤E a t)
    (up : ∀ a,0≤U a s₀)
    (du : ∀ a t,t∈Ici s₀→HasDerivAt (U a) (2*E a t*U a t) t)
    (weighted : Integrable (fun z : Y×ℝ=>(1+z.2)⁻¹^2*U z.1 z.2)
      (μ.prod (volume.restrict (Ici s₀)))) :
    ∃ a,U a s₀=0 := by
  have Q := weighted.prod_right_ae
  let _ : (ae μ).NeBot := by
    rw [ae_neBot]
    intro Z
    exact nonzero (by simp [Z])
  obtain ⟨a,aQ⟩ := Q.exists
  exact ⟨a,actual_weighted_parallel_amplitude_zero_on_far_ray s₀ (U a) (E a)
    (Ec a) (en a) (up a) (du a) aQ⟩

#print axioms actual_weighted_parallel_amplitude_zero_on_far_ray
#print axioms actual_weighted_parallel_amplitude_zero_on_one_true_cylindrical_ray
end
end EMClassification.Tod3.SpinEnd