import integration_tod3.SpinActualEveryActualOriginalCartesianErnstAndGraphEstimatePaysTheSingleVanishingBudgetForTheUnscaledTwoSignedFieldRim

namespace EMClassification.Tod3.SpinEnd
open Set Filter Function SpinClifford SwitchedFlux PairedGeometry EMClassification.PairedFlux
open scoped Topology BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4600000

def actualSpinOuterWeakRimAllowance (r:ℝ):ℝ:=4*Real.sqrt (Real.sqrt r)

theorem actual_spin_one_explicit_genuine_radius_absorbs_the_weak_graph_loss_the_log_Ernst_prices_and_the_unscaled_two_field_error
    {X:Type*} {f:Filter X} (r Λ:X→ℝ) (A:ℝ) (ap:1≤A) (far:Tendsto r f atTop)
    (lap:∀ᶠx in f,0≤Λ x ∧ Λ x≤A*r x):
    let q:=fun x=>actualSpinOuterWeakRimAllowance (r x)
    let η:=fun x=>40*A^2*q x/r x
    (∀ᶠx in f,1≤r x ∧ 1≤q x ∧ q x≤r x ∧ 1+Real.log (r x)≤q x ∧
      A*(r x)^(-(2:ℝ)+1/24)≤A*q x/(r x)^2 ∧ η x≤1/2) ∧
    Tendsto η f (𝓝 0) ∧ Tendsto (fun x=>Λ x*(η x)^2) f (𝓝 0):=by
  intro q η
  let z:=fun x=>Real.sqrt (Real.sqrt (r x))
  let K:=160*A^2
  have K0:0≤K:=by dsimp [K];positivity
  have A0:0≤A:=zero_le_one.trans ap
  have zF:Tendsto z f atTop:=Real.tendsto_sqrt_atTop.comp (Real.tendsto_sqrt_atTop.comp far)
  have prep:∀ᶠx in f,1≤r x ∧ 2≤z x ∧ 0<r x ∧ (z x)^4=r x ∧ η x=K/(z x)^3:=by
    filter_upwards [far.eventually_ge_atTop 1,zF.eventually_ge_atTop 2] with x hr hz
    have r0:0<r x:=zero_lt_one.trans_le hr
    have z0:0<z x:=by linarith only [hz]
    have zz:(z x)^2=Real.sqrt (r x):=Real.sq_sqrt (Real.sqrt_nonneg _)
    have z4:(z x)^4=r x:=by rw [show (z x)^4=((z x)^2)^2 by ring,zz,Real.sq_sqrt r0.le]
    refine ⟨hr,hz,r0,z4,?_⟩
    change 40*A^2*(4*z x)/r x=160*A^2/(z x)^3
    rw [←z4];field_simp;ring
  have ds (c:ℝ):Tendsto (fun x=>c/z x) f (𝓝 0):=by
    simpa only [div_eq_mul_inv,Function.comp_apply,mul_zero] using (tendsto_inv_atTop_zero.comp zF).const_mul c
  have et:Tendsto η f (𝓝 0):=by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (ds K)
    · filter_upwards [prep] with x d;rw [d.2.2.2.2];positivity
    · filter_upwards [prep] with x d
      rw [d.2.2.2.2]
      have h:=d.2.1
      have z0:0<z x:=by linarith only [h]
      have z1:1≤z x:=by linarith only [h]
      have zz:=pow_le_pow_right₀ z1 (by decide : 1≤3)
      rw [pow_one] at zz
      exact div_le_div_of_nonneg_left K0 z0 zz
  refine ⟨?_,et,?_⟩
  · filter_upwards [prep,et.eventually_le_const (by norm_num : (0:ℝ)<1/2)] with x d t
    obtain ⟨hr,hz,r0,z4,_⟩:=d
    have z0:0<z x:=by linarith only [hz]
    have z1:1≤z x:=by linarith only [hz]
    have root:(r x)^(1/4:ℝ)=z x:=by
      change _=Real.sqrt (Real.sqrt (r x))
      rw [Real.sqrt_eq_rpow,Real.sqrt_eq_rpow,←Real.rpow_mul r0.le]
      norm_num
    have pwr:(r x)^(1/24:ℝ)≤z x:=root ▸ Real.rpow_le_rpow_of_exponent_le hr (by norm_num)
    have l:Real.log (r x)=4*Real.log (z x):=by rw [←z4,Real.log_pow];norm_num
    have zc:4*z x≤r x:=by
      rw [←z4]
      have t:(2:ℝ)^3≤(z x)^3:=pow_le_pow_left₀ (by norm_num) hz 3
      nlinarith only [mul_nonneg (by nlinarith only [t] : 0≤(z x)^3-4) z0.le]
    have pow:(r x)^(-(2:ℝ)+1/24)=(r x)^(1/24:ℝ)/(r x)^2:=by
      rw [Real.rpow_add r0,Real.rpow_neg r0.le,Real.rpow_two,mul_comm]
      exact (div_eq_mul_inv _ _).symm
    change 1≤r x ∧ 1≤4*z x ∧ 4*z x≤r x ∧ 1+Real.log (r x)≤4*z x ∧ _≤A*(4*z x)/(r x)^2 ∧ _
    refine ⟨hr,by linarith only [hz],zc,by rw [l];linarith only [Real.log_le_sub_one_of_pos z0],?_,t⟩
    rw [pow,mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (by linarith only [pwr,hz]) (sq_nonneg _)) A0
  · apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (ds (A*K^2))
    · exact lap.mono (fun _ h=>mul_nonneg h.1 (sq_nonneg _))
    · filter_upwards [prep,lap] with x d h
      obtain ⟨_,hz,_,z4,t⟩:=d
      have z0:0<z x:=by linarith only [hz]
      rw [t]
      calc
        _≤(A*r x)*(K/(z x)^3)^2:=mul_le_mul_of_nonneg_right h.2 (sq_nonneg _)
        _=A*K^2/(z x)^2:=by rw [←z4];field_simp
        _≤_:=div_le_div_of_nonneg_left (mul_nonneg A0 (sq_nonneg _)) z0 (by nlinarith only [mul_nonneg (show 0≤z x-1 by linarith only [hz]) z0.le])

#print axioms actual_spin_one_explicit_genuine_radius_absorbs_the_weak_graph_loss_the_log_Ernst_prices_and_the_unscaled_two_field_error
end
end EMClassification.Tod3.SpinEnd