import _native_ldh_flux_15.C30RSeatFluxInwardArrays

/-! Original-measurement radii s=|y|/μ. A genuine conformal metric limit
and the genuine lapse ratio give the whole uniformly elliptic metric
window, including its inverse, on the same escaping filter. -/
namespace EMClassification.Tod3.C30RSeatFlux
open Filter Function Matrix SpinClifford
open scoped Topology Matrix
noncomputable section
set_option autoImplicit false

theorem positive_mass_conformal_limit_gives_the_full_original_metric_window
    {J:Type*}{f:Filter J} (r ell:J→ℝ)(g:J→SpinRealMatrix)(μ:ℝ)(μp:0<μ)
    (far:Tendsto r f atTop) (lapse:Tendsto (fun y=>ell y/r y) f (𝓝 μ⁻¹))
    (trueMetric:Tendsto (fun y=>ell y^2 • g y) f (𝓝 1)):
    ∀ᶠy in f, let s:=r y/μ
      1≤s ∧ s/2≤ell y ∧ ell y≤2*s ∧
      (∀i j,|(s^2 • g y) i j|≤2) ∧ (∀i j,|((s^2 • g y)⁻¹) i j|≤2) := by
  let s:=fun y=>r y/μ
  have sf:Tendsto s f atTop:=by
    apply tendsto_atTop.mpr
    intro t
    exact (far.eventually_ge_atTop (t*μ)).mono (fun y h=>(le_div_iff₀ μp).mpr h)
  have ls:Tendsto (fun y=>ell y/s y) f (𝓝 1):=by
    have H:=lapse.mul_const μ
    rw [inv_mul_cancel₀ μp.ne'] at H
    exact H.congr (fun y=>by simp [s,div_eq_mul_inv];ring)
  have g1:Tendsto (fun y=>s y^2 • g y) f (𝓝 1):=by
    have t:=((ls.inv₀ one_ne_zero).pow 2).smul trueMetric
    rw [inv_one,one_pow,one_smul] at t
    apply t.congr'
    filter_upwards [sf.eventually_ge_atTop 1,ls.eventually_const_lt (by norm_num : (0:ℝ)<1)] with y ge pos
    have sp:0<s y:=zero_lt_one.trans_le ge
    have lp:ell y≠0:=by intro eq;rw [eq,zero_div] at pos;exact (lt_irrefl _ pos)
    rw [smul_smul,show ((ell y/s y)⁻¹)^2*(ell y)^2=(s y)^2 by field_simp [sp.ne',lp]]
  have rin:ContinuousAt Ring.inverse ((1:SpinRealMatrix).det):=by
    rw [Matrix.det_one,show (Ring.inverse:ℝ→ℝ)=(fun x:ℝ=>x⁻¹) from funext Ring.inverse_eq_inv]
    exact continuousAt_inv₀ one_ne_zero
  have gi:Tendsto (fun y=>(s y^2 • g y)⁻¹) f (𝓝 1):=by
    have H:Tendsto (fun y=>(s y^2 • g y)⁻¹) f (𝓝 ((1:SpinRealMatrix)⁻¹)):=(continuousAt_matrix_inv (1:SpinRealMatrix) rin).tendsto.comp g1
    rw [inv_one] at H
    exact H
  have prices (a:J→SpinRealMatrix)(v:Tendsto a f (𝓝 1)):
      ∀ᶠ y in f,∀i j,|a y i j|≤2 := by
    rw [eventually_all]
    intro i
    rw [eventually_all]
    intro j
    have ent: Tendsto (fun y=>|a y i j|) f (𝓝 |(1:SpinRealMatrix) i j|):=
      (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp v i) j).abs
    apply ent.eventually_le_const
    by_cases ij:i=j
    · subst j;simp
    · simp [Matrix.one_apply,ij]
  filter_upwards [sf.eventually_ge_atTop 1,ls.eventually_const_le (by norm_num:(1/2:ℝ)<1),
    ls.eventually_le_const (by norm_num:(1:ℝ)<2),prices _ g1,prices _ gi] with y sr ll uu pr uinv
  have sp:0<s y:=zero_lt_one.trans_le sr
  exact ⟨sr,by linarith only [(le_div_iff₀ sp).mp ll],(div_le_iff₀ sp).mp uu,pr,uinv⟩

#print axioms positive_mass_conformal_limit_gives_the_full_original_metric_window
end
end EMClassification.Tod3.C30RSeatFlux
