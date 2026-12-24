import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Every sufficiently weak original exponent can be decreased,
once, to an explicit finite dyadic chain. The chain crosses the
critical exponent via 2/3→4/3, never invokes a p=1 Newton bound,
and only then invokes the p=2 critical monopole. -/
namespace EMClassification.Tod3.RestNewton
open Filter
open scoped Topology
noncomputable section
set_option autoImplicit false

def restDyadicExponent (n : ℕ) : ℝ := (2/3:ℝ)/(2:ℝ)^n

theorem rest_dyadic_exponent_pos (n : ℕ) : 0<restDyadicExponent n := by
  unfold restDyadicExponent
  positivity

theorem rest_dyadic_exponent_le (n : ℕ) : restDyadicExponent n≤(2/3:ℝ) := by
  unfold restDyadicExponent
  have H : (1:ℝ)≤(2:ℝ)^n := one_le_pow₀ (by norm_num)
  exact (div_le_iff₀ (by positivity)).mpr
    (le_mul_of_one_le_right (by norm_num) H)

theorem rest_dyadic_exponent_succ (n : ℕ) :
    2*restDyadicExponent (n+1)=restDyadicExponent n := by
  unfold restDyadicExponent
  rw [pow_succ]
  ring

theorem rest_dyadic_exponent_goes_zero :
    Tendsto restDyadicExponent atTop (𝓝 0) := by
  have H : Tendsto (fun n : ℕ=>(2:ℝ)^n) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  change Tendsto (fun n : ℕ=>(2/3:ℝ)/(2:ℝ)^n) atTop (𝓝 0)
  simpa only [div_eq_mul_inv,mul_zero,Function.comp_apply] using
    (tendsto_inv_atTop_zero.comp H).const_mul (2/3:ℝ)

theorem rest_existing_critical_via_finite_dyadic_improvement
    (P : ℝ→Prop) (σ : ℝ) (hσ : 0<σ)
    (seed : ∀ b,0<b→b≤σ→P b)
    (subcritical : ∀ b,0<b→2*b<1→P b→P (2*b))
    (cross : P (2/3:ℝ)→P 1) :
    P 1 := by
  have provePartial (n : ℕ) : P (restDyadicExponent n)→P (2/3:ℝ) := by
    induction n with
    | zero =>
      intro h
      simpa only [restDyadicExponent,pow_zero,div_one] using h
    | succ n ih =>
      intro h
      apply ih
      have A := rest_dyadic_exponent_le n
      have E := rest_dyadic_exponent_succ n
      have HH : 2*restDyadicExponent (n+1)<1 := by linarith only [A,E]
      have result := subcritical _ (rest_dyadic_exponent_pos (n+1)) HH h
      rwa [E] at result
  have H : ∀ᶠ n in atTop,restDyadicExponent n<σ :=
    rest_dyadic_exponent_goes_zero (Iio_mem_nhds hσ)
  obtain ⟨n,hn⟩ := H.exists
  exact cross (provePartial n (seed _ (rest_dyadic_exponent_pos n) hn.le))

#print axioms rest_dyadic_exponent_goes_zero
#print axioms rest_existing_critical_via_finite_dyadic_improvement
end
end EMClassification.Tod3.RestNewton
