import C30RTod5TheSameActualSpacelikeFiniteMeridianProducesItsOwnRegularPositiveHalfGraphBeforeOddReflectionR3

import Mathlib.Analysis.SpecialFunctions.Log.Deriv

namespace EMClassification.Tod4
open Set Function Filter ContinuousLinearMap
open scoped Topology ContDiff
noncomputable section
set_option autoImplicit false

local notation "Ang" => (ℝ×ℝ)
local notation "E" => (ℝ×(ℝ×Ang))

private def nativeFiniteRegularTimeAxis : E→L[ℝ]ℝ := ContinuousLinearMap.fst ℝ ℝ (ℝ×Ang)
private def nativeFiniteRegularSpaceAxis : E→L[ℝ]ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ Ang).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ×Ang))

/-- The zero-clock unequal normal units of the actual ordinary
writer have reciprocal weights. Thus the regular angular
writer reads the same old time with a log ratio and the
constant offset `log μ`, not a new normalization. -/
def c30rTod5NativeFiniteRindlerClock (κ μ:ℝ) (z:E):ℝ :=
  (Real.log (z.2.1+z.1)-Real.log (z.2.1-z.1)-2*Real.log μ)/(2*κ)

def c30rTod5NativeFiniteRindlerPoint (ρ ζ:ℝ)(α:Ang):E:=
  (ρ*Real.sinh ζ,ρ*Real.cosh ζ,α)

theorem c30rTod5_the_true_unequal_normal_ratio_clock_reads_the_old_time_and_its_actual_full_regular_covector
    (κ μ ρ t:ℝ)(k:0<κ)(r:0<ρ)(α:Ang):
    let ζ:=κ*t+Real.log μ
    let p:=c30rTod5NativeFiniteRindlerPoint ρ ζ α
    c30rTod5NativeFiniteRindlerClock κ μ p=t ∧
    ∀w:E,ρ*fderiv ℝ (c30rTod5NativeFiniteRindlerClock κ μ) p w=
      (Real.cosh ζ*w.1-Real.sinh ζ*w.2.1)/κ :=by
  intro ζ p
  let A:=nativeFiniteRegularSpaceAxis+nativeFiniteRegularTimeAxis
  let B:=nativeFiniteRegularSpaceAxis-nativeFiniteRegularTimeAxis
  have a:A p=ρ*Real.exp ζ:=by
    change ρ*Real.cosh ζ+ρ*Real.sinh ζ=ρ*Real.exp ζ
    rw [Real.cosh_eq,Real.sinh_eq]
    ring
  have b:B p=ρ*Real.exp (-ζ):=by
    change ρ*Real.cosh ζ-ρ*Real.sinh ζ=ρ*Real.exp (-ζ)
    rw [Real.cosh_eq,Real.sinh_eq]
    ring
  have ap:0<A p:=a.symm ▸ mul_pos r (Real.exp_pos _)
  have bp:0<B p:=b.symm ▸ mul_pos r (Real.exp_pos _)
  refine ⟨?_,?_⟩
  · change (Real.log (A p)-Real.log (B p)-2*Real.log μ)/(2*κ)=t
    rw [a,b,Real.log_mul r.ne' (Real.exp_pos ζ).ne',Real.log_mul r.ne' (Real.exp_pos (-ζ)).ne',
      Real.log_exp,Real.log_exp]
    dsimp only [ζ]
    field_simp [k.ne'] <;> ring
  · intro w
    have da:HasFDerivAt (fun z:E=>Real.log (A z)) ((A p)⁻¹ • A) p:=
      (Real.hasDerivAt_log ap.ne').comp_hasFDerivAt p A.hasFDerivAt
    have db:HasFDerivAt (fun z:E=>Real.log (B z)) ((B p)⁻¹ • B) p:=
      (Real.hasDerivAt_log bp.ne').comp_hasFDerivAt p B.hasFDerivAt
    have d:HasFDerivAt (c30rTod5NativeFiniteRindlerClock κ μ)
        ((2*κ)⁻¹ • ((A p)⁻¹ • A-(B p)⁻¹ • B)) p:=
      (((da.sub db).sub_const (2*Real.log μ)).const_mul ((2*κ)⁻¹)).congr_of_eventuallyEq
        (Eventually.of_forall (fun z=>by change (Real.log (A z)-Real.log (B z)-2*Real.log μ)/(2*κ)=_;rw [div_eq_inv_mul] <;> rfl))
    rw [d.fderiv,a,b]
    change ρ*((2*κ)⁻¹*((ρ*Real.exp ζ)⁻¹*(w.2.1+w.1)-
      (ρ*Real.exp (-ζ))⁻¹*(w.2.1-w.1)))=(Real.cosh ζ*w.1-Real.sinh ζ*w.2.1)/κ
    rw [Real.cosh_eq,Real.sinh_eq,Real.exp_neg]
    field_simp [k.ne',r.ne',(Real.exp_pos ζ).ne'] <;> ring

/-- The value of the same regular clock covector on the
true regular vertical axis stays uniformly bounded after
multiplication by the radius. This is the pairing needed
to pass a bounded rapidity to the regular future observer. -/
theorem c30rTod5_on_every_bounded_old_time_strip_the_radius_weighted_regular_time_pairing_is_uniform
    (κ μ ρ t T:ℝ)(kp:0<κ)(rp:0<ρ)(tt:|t|≤T)(α:Ang):
    let ζ:=κ*t+Real.log μ
    let p:=c30rTod5NativeFiniteRindlerPoint ρ ζ α
    let e₀:E:=(1,0,0)
    |ρ*fderiv ℝ (c30rTod5NativeFiniteRindlerClock κ μ) p e₀|≤
      Real.exp (κ*T+|Real.log μ|)/κ :=by
  intro ζ p e₀
  have hkt:|κ*t|≤κ*T:=by
    rw [abs_mul,abs_of_pos kp]
    exact mul_le_mul_of_nonneg_left tt kp.le
  have H:|ζ|≤κ*T+|Real.log μ|:=
    (abs_add_le (κ*t) (Real.log μ)).trans (add_le_add hkt (le_rfl : |Real.log μ|≤|Real.log μ|))
  have h₀:=Real.exp_le_exp.mpr ((le_abs_self _).trans H)
  have h₁:=Real.exp_le_exp.mpr ((neg_le_abs _).trans H)
  have c:Real.cosh ζ≤Real.exp (κ*T+|Real.log μ|):=by
    rw [Real.cosh_eq]
    linarith only [h₀,h₁]
  have cp:0<Real.cosh ζ:=by
    rw [Real.cosh_eq]
    positivity
  rw [(c30rTod5_the_true_unequal_normal_ratio_clock_reads_the_old_time_and_its_actual_full_regular_covector
    κ μ ρ t kp rp α).2 e₀]
  change |(Real.cosh ζ*1-Real.sinh ζ*0)/κ|≤_
  rw [mul_one,mul_zero,sub_zero,abs_of_pos (div_pos cp kp)]
  exact div_le_div_of_nonneg_right c kp.le

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_true_unequal_normal_ratio_clock_reads_the_old_time_and_its_actual_full_regular_covector
#print axioms EMClassification.Tod4.c30rTod5_on_every_bounded_old_time_strip_the_radius_weighted_regular_time_pairing_is_uniform
