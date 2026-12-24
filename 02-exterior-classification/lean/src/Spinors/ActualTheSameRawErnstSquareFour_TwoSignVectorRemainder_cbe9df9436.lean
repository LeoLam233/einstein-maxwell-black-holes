import integration_tod3.SpinActualTheOneNormalizedNativeFieldBudgetPaysAllFourUnscaledCartanTermsInTheDiracBoundaryRemainder

namespace EMClassification.Tod3.SpinEnd
open Set Filter Function SpinClifford SwitchedFlux PairedGeometry EMClassification.PairedFlux
open scoped Topology BigOperators Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 6200000

structure ActualOriginalSmallTiltUnscaledMaxwellAt (S:ActualPairSlot) (E X dΛ dp db da dj:V3) (Λ b η H:ℝ):Prop where
  high:1≤Λ
  lapse:Λ≤S.n
  small:0≤η ∧ η≤1/2
  square:Λ^2=S.p^2+b^2+S.a^2+S.j^2-1
  shear:sq3 X-S.n^2= -(Λ^2)
  differential:Λ • dΛ=S.p • dp+b • db+S.a • da+S.j • dj
  maxwell:dp=S.n • E-cross3 X S.magnetic ∧ db=(-S.n) • S.magnetic-cross3 X E ∧ da=S.n • S.E₁-cross3 X S.B₁ ∧ dj=(-S.n) • S.B₁-cross3 X S.E₁
  shift:sq3 (S.n⁻¹ • X)≤η^2
  dpBound:sq3 (S.n⁻¹ • dp)≤H^2
  dbBound:sq3 (S.n⁻¹ • db)≤η^2
  daBound:sq3 (S.n⁻¹ • da)≤η^4
  djBound:sq3 (S.n⁻¹ • dj)≤η^4
  realPart:|S.a|≤H
  imagPart:|S.j|≤H
  rotation:|b/S.m|≤η

theorem actual_spin_real_vector_goes_to_zero_from_its_true_finite_frame_components
    {X:Type*} {f:Filter X} (v:X→V3) (w:X→ℝ) (lim:Tendsto w f (𝓝 0)) (bound:∀i,∀ᶠz in f,|v z i|≤w z):
    Tendsto v f (𝓝 0):=by
  apply tendsto_pi_nhds.mpr
  intro i
  change Tendsto (fun z=>v z i) f (𝓝 0)
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simp only [sub_zero,Real.norm_eq_abs]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds lim (Eventually.of_forall (fun z=>abs_nonneg _)) (bound i)

theorem actual_spin_both_real_signed_original_Maxwell_fields_converge_to_the_actual_lapse_gradient_at_unscaled_flux_accuracy
    {Y:Type*} {f:Filter Y} (S:Y→ActualPairSlot) (E X dΛ dp db da dj:Y→V3) (Λ b η:Y→ℝ) (H:ℝ) (hH:1≤H)
    (far:Tendsto Λ f atTop) (err:Tendsto (fun z=>Λ z*(η z)^2) f (𝓝 0))
    (reg:∀ᶠz in f,ActualOriginalSmallTiltUnscaledMaxwellAt (S z) (E z) (X z) (dΛ z) (dp z) (db z) (da z) (dj z) (Λ z) (b z) (η z) H):
    ∀s:ℝ,|s|≤1→Tendsto (fun z=>Λ z • (EStar (S z) (E z) (b z)-(s/2) • cross3 (X z) (S z).c)-dΛ z) f (𝓝 0):=by
  intro s hs
  let V:=fun z=>EStar (S z) (E z) (b z)-(s/2) • cross3 (X z) (S z).c
  let u:=fun z=>Λ z*(η z)^2
  have uL:Tendsto u f (𝓝 0):=err
  have all:=reg.mono (fun z d=>actual_spin_the_real_signed_normalized_Maxwell_rows_pay_every_term_in_the_unscaled_lapse_differential (S z) (E z) (X z) (dp z) (db z) (da z) (dj z) (Λ z) (b z) (η z) H s d.high d.lapse d.small.1 d.small.2 hH hs d.square d.shear d.maxwell d.shift d.dpBound d.dbBound d.daBound d.djBound d.realPart d.imagPart d.rotation)
  have rate (k:ℝ):Tendsto (fun z=>k*u z) f (𝓝 0):=by simpa only [mul_zero] using uL.const_mul k
  have absLimit {a c:Y→ℝ} (est:∀ᶠz in f,|a z|≤c z) (cost:Tendsto c f (𝓝 0)):Tendsto a f (𝓝 0):=by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr;simp only [sub_zero,Real.norm_eq_abs]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds cost (Eventually.of_forall (fun z=>abs_nonneg _)) est
  have Λinv:=tendsto_inv_atTop_zero.comp far
  have pb:Tendsto (fun z=>Λ z-(S z).p) f (𝓝 0):=by
    apply absLimit (all.mono (fun _ e=>e.1))
    have v:=(rate 9).add (Λinv.const_mul (2*H^2+1))
    simpa only [mul_zero,add_zero,div_eq_mul_inv,Function.comp_apply] using v
  have nb:Tendsto (fun z=>Λ z-(S z).n) f (𝓝 0):=absLimit (all.mono (fun _ e=>e.2.1)) (rate 9)
  have nf:Tendsto (fun z=>(S z).n) f atTop:=by
    apply tendsto_atTop.mpr
    intro t
    filter_upwards [far.eventually_ge_atTop t,reg] with z hz h;exact hz.trans h.lapse
  have ratio:Tendsto (fun z=>Λ z/(S z).n) f (𝓝 1):=by
    have v:=((nb.mul (tendsto_inv_atTop_zero.comp nf)).add_const (1:ℝ))
    rw [zero_mul,zero_add] at v
    apply v.congr'
    filter_upwards [reg] with z hz
    have np:0<(S z).n:=(lt_of_lt_of_le zero_lt_one hz.high).trans_le hz.lapse
    change (Λ z-(S z).n)*(S z).n⁻¹+1=Λ z/(S z).n
    field_simp;ring
  apply actual_outer_same_lambda_derivative_rate_erases_signed_error Λ (fun z=>(S z).n) (fun z=>(S z).p) b (fun z=>(S z).a) (fun z=>(S z).j) dΛ dp db da dj V
    (reg.mono (fun z h=>let v:=zero_lt_one.trans_le h.high;⟨v,v.trans_le h.lapse,h.differential⟩)) ratio pb nb ⟨H^2,sq_nonneg _,reg.mono (fun _ h=>h.dpBound)⟩
  · exact actual_spin_real_vector_goes_to_zero_from_its_true_finite_frame_components _ _ (rate 9) (fun i=>all.mono (fun _ e=>(e.2.2 i).1))
  · exact actual_spin_real_vector_goes_to_zero_from_its_true_finite_frame_components _ _ (rate (3*H)) (fun i=>all.mono (fun _ e=>(e.2.2 i).2.1))
  · exact actual_spin_real_vector_goes_to_zero_from_its_true_finite_frame_components _ _ (rate (3*H)) (fun i=>all.mono (fun _ e=>(e.2.2 i).2.2.1))
  · exact actual_spin_real_vector_goes_to_zero_from_its_true_finite_frame_components _ _ (rate (32*H)) (fun i=>all.mono (fun _ e=>(e.2.2 i).2.2.2))

#print axioms actual_spin_both_real_signed_original_Maxwell_fields_converge_to_the_actual_lapse_gradient_at_unscaled_flux_accuracy
end
end EMClassification.Tod3.SpinEnd