import integration_tod3.SpinActualTailAnnulusPrice
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! C30R L5035–47. The actual cutoff Dirac error is integrated only
on its physical support, and estimated using the same weighted norm
of the genuine distributional annihilator. -/
namespace EMClassification.Tod3.SpinEnd
open Set Filter Function MeasureTheory
open scoped Topology ENNReal
noncomputable section

theorem actual_supported_tail_Dirac_cutoff_decay
    {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (ω s m : X→ℝ) (w : ∀ x,0<ω x) (wm : Measurable ω)
    (mm : AEStronglyMeasurable m μ) (m₀ : ∀ x,0≤m x)
    (U : Integrable (fun x=>ω x*(m x)^2) μ)
    (C D B : ℝ) (C₀ : 0≤C) (T : ℕ→ℝ) (T₀ : ∀ n,1≤T n)
    (Tlim : Tendsto T atTop atTop)
    (K : ℕ→Set X) (Kmeas : ∀ n,MeasurableSet (K n)) (Kfin : ∀ n,μ (K n)≠∞)
    (area : ∀ n,μ.real (K n)≤C*T n)
    (window : ∀ n x,x∈K n→T n≤s x ∧ s x≤2*T n)
    (ωtail : ∀ n x,x∈K n→ω x=((1+s x)^2)⁻¹)
    (e : ℕ→X→ℝ) (eM : ∀ n,AEStronglyMeasurable (e n) μ)
    (off : ∀ n x,x∉K n→e n x=0)
    (qe : ∀ n x,x∈K n→0≤e n x ∧ e n x≤(4*D^2/(T n)^2)*m x) :
    (∀ n,Integrable (e n) μ) ∧
      Tendsto (fun n=>B/T n+∫ x,e n x ∂μ) atTop (𝓝 0) := by
  have u0 : ∀ x,0≤ω x*(m x)^2 := fun x=>mul_nonneg (w x).le (sq_nonneg _)
  let mass := ∫ x,ω x*(m x)^2 ∂μ
  have Cut (n : ℕ) : Integrable (e n) μ ∧
      (∫ x,e n x ∂μ)≤4*D^2*Real.sqrt ((9*C/T n)*mass) := by
    have t : 0<T n := zero_lt_one.trans_le (T₀ n)
    obtain ⟨I,P⟩ := actual_tail_inverse_weight_mass μ (K n) (Kmeas n) (Kfin n)
      s ω wm (T n) C (T₀ n) (area n) (window n) (ωtail n)
    have L := actual_annular_Dirac_energy_sqrt_price (μ:=μ.restrict (K n)) (C:=9*C) t w wm
      (mm.mono_measure Measure.restrict_le_self) m₀ ((eM n).mono_measure Measure.restrict_le_self)
      ((ae_restrict_mem (μ:=μ) (Kmeas n)).mono fun x hx=>qe n x hx)
      U.integrableOn I P
    have E : (K n).indicator (e n)=e n := by
      funext x
      by_cases h : x∈K n
      · exact indicator_of_mem h _
      · rw [indicator_of_notMem h,off n x h]
    have integ := (integrable_indicator_iff (Kmeas n)).2 L.1
    rw [E] at integ
    have r := L.2
    rw [←integral_indicator (Kmeas n),E] at r
    refine ⟨integ,r.trans ?_⟩
    apply mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (by positivity)
    exact mul_le_mul_of_nonneg_left (setIntegral_le_integral U (ae_of_all _ u0)) (by positivity)
  have in0 (n : ℕ) : 0≤∫ x,e n x ∂μ := by
    apply integral_nonneg
    intro x
    change 0≤e n x
    by_cases h : x∈K n
    · exact (qe n x h).1
    · rw [off n x h]
  have t0 : Tendsto (fun n=>(T n)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp Tlim
  have t1 : Tendsto (fun n=>B/T n) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv,mul_zero] using t0.const_mul B
  have t2 : Tendsto (fun n=>(9*C/T n)*mass) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv,mul_zero,zero_mul] using (t0.const_mul (9*C)).mul_const mass
  have t3 : Tendsto (fun n=>4*D^2*Real.sqrt ((9*C/T n)*mass)) atTop (𝓝 0) := by
    have r := Real.continuous_sqrt.continuousAt.tendsto.comp t2
    change Tendsto (fun n=>Real.sqrt ((9*C/T n)*mass)) atTop (𝓝 (Real.sqrt 0)) at r
    simpa only [Real.sqrt_zero,mul_zero] using r.const_mul (4*D^2)
  have t4 : Tendsto (fun n=>∫ x,e n x ∂μ) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds t3
      (Eventually.of_forall in0) (Eventually.of_forall fun n=>(Cut n).2)
  exact ⟨fun n=>(Cut n).1,by simpa only [zero_add] using t1.add t4⟩

#print axioms actual_supported_tail_Dirac_cutoff_decay
end
end EMClassification.Tod3.SpinEnd
