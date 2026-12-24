import integration_tod3.SpinActualMarkedCompactRayAnnulus

/-! C30R L4960–5012: the physical growing endpoint fixes a
positive mass on one and the same annulus independently of the
support of the compact corrections. No measurability of a
chosen angular integrating-factor normalizer is needed. -/
namespace EMClassification.Tod3.SpinEnd
open Set Filter Function MeasureTheory SpinClifford SpinRegularization
open scoped Topology ContDiff NNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 11500000

theorem actual_growing_ray_inverse_factor_lower
    {s₀ M s : ℝ} {E : ℝ→ℝ} (Ec : Continuous E)
    (Ed : IntegrableOn (fun t=>E t-1) (Ici s₀))
    (bill : (∫ t in Ici s₀,|E t-1|)≤M) (hs : s₀≤s) :
    Real.exp ((s₀-2*M)/2)≤spinRayIntegratingFactor s₀ E s*(cylindricalB₀ s₀ E)⁻¹ := by
  have B := cylindricalB₀_uniform_bounds
    ((setIntegral_mono_set Ed.abs (Eventually.of_forall fun _=>abs_nonneg _)
      (Eventually.of_forall fun _ ht=>(Ioi_subset_Ici_self ht))).trans bill)
  have J := (spin_ray_factor_bounds Ec Ed bill hs).1
  have L := (inv_le_inv₀ (Real.exp_pos _) (cylindricalB₀_pos s₀ E)).2 B.2
  have T := mul_le_mul J L (inv_nonneg.mpr (Real.exp_nonneg _))
    (le_of_lt (positive_spin_ray_factor s₀ E s))
  rw [←Real.exp_neg,←Real.exp_add] at T
  exact (Real.exp_le_exp.mpr (by linarith only [hs])).trans T

theorem actual_growing_fixed_ray_regularizer_has_prescribed_endpoint
    {s₀ : ℝ} {E U τ Λ : ℝ→ℝ}
    (Ec : Continuous E) (Ed : IntegrableOn (fun t=>E t-1) (Ioi s₀))
    (trace : U=ᶠ[atTop](fun t=>(Λ t)^2))
    (Λlim : Tendsto (fun t=>Λ t*Real.exp (-t)) atTop (𝓝 1))
    (τlim : Tendsto (fun t=>τ t*Real.exp (-t)) atTop (𝓝 0)) :
    Tendsto (fun t=>f (U t) (τ t)/spinRayIntegratingFactor s₀ E t)
      atTop (𝓝 ((cylindricalB₀ s₀ E)⁻¹)) := by
  have L := actual_cylindrical_amplitude Ec Ed Λlim τlim
  simp only [one_pow,f,zero_pow (by decide : (2:ℕ)≠0),add_zero,Real.sqrt_one,one_div] at L
  exact L.congr' (trace.mono fun t tEq=>by
    change f ((Λ t)^2) (τ t)/spinRayIntegratingFactor s₀ E t=
      f (U t) (τ t)/spinRayIntegratingFactor s₀ E t
    rw [tEq])

theorem actual_growing_true_radial_annulus_lower
    {Y : Type*} [MeasurableSpace Y] (μ : Measure Y) [SFinite μ] [IsFiniteMeasure μ]
    (s₀ M : ℝ) (electric v dv : Y→ℝ→ℝ)
    (Ec : ∀ a,Continuous (electric a))
    (Edev : ∀ a,IntegrableOn (fun t=>electric a t-1) (Ici s₀))
    (Eprice : ∀ a,(∫ t in Ici s₀,|electric a t-1|)≤M)
    (dvC : ∀ a,Continuous (dv a)) (dvEv : ∀ a t,HasDerivAt (v a) (dv a t) t)
    (lim : ∀ a,Tendsto (fun t=>v a t/spinRayIntegratingFactor s₀ (electric a) t)
      atTop (𝓝 ((cylindricalB₀ s₀ (electric a))⁻¹))) :
    let q := fun a : Y×ℝ=>(v a.1 a.2)^2
    let r := fun a : Y×ℝ=>2*dv a.1 a.2-v a.1 a.2*electric a.1 a.2
    let top := μ.prod (volume.restrict (Ioi s₀))
    let ann := μ.prod (volume.restrict (Ioc s₀ (s₀+1)))
    Integrable q ann →
    Integrable (fun a=>(r a)^2) top →
    Real.exp (s₀-2*M)*μ.real univ≤
      2*(∫ a,q a ∂ann)+(Real.exp (2*M)/2)*(∫ a,(r a)^2 ∂top) := by
  intro q r top ann Q R
  let C := Real.exp (2*M)/4
  let c := Real.exp (s₀-2*M)
  have cp : 0≤C := by unfold C; positivity
  have trueRead (a : Y) (Ri : IntegrableOn (fun t=>(r (a,t))^2) (Ioi s₀))
      (t : ℝ) (ht : t∈Ioc s₀ (s₀+1)) :
      c≤2*q (a,t)+(2*C)*(∫ l in Ioi s₀,(r (a,l))^2) := by
    let I := spinRayIntegratingFactor s₀ (electric a)
    let b := (cylindricalB₀ s₀ (electric a))⁻¹
    have sub : Ioi t⊆Ioi s₀ := fun l hl=>ht.1.trans hl
    have H := spin_radial_actual_limit_bound (Ec a) (Edev a) (Eprice a) ht.1.le
      (dvC a) (dvEv a) (Ri.mono_set sub) (lim a)
    have Hol : (v a t-I t*b)^2≤C*(∫ l in Ioi s₀,(r (a,l))^2) :=
      H.trans (mul_le_mul_of_nonneg_left
        (setIntegral_mono_set Ri (ae_of_all _ fun _=>sq_nonneg _) (ae_of_all volume fun _ h=>sub h)) cp)
    have J := pow_le_pow_left₀ (Real.exp_nonneg _)
      (actual_growing_ray_inverse_factor_lower (Ec a) (Edev a) (Eprice a) ht.1.le) 2
    rw [show (Real.exp ((s₀-2*M)/2))^2=c by
      unfold c; rw [pow_two,←Real.exp_add]; congr 1; ring] at J
    change c≤2*(v a t)^2+2*C*(∫ l in Ioi s₀,(r (a,l))^2)
    have K := mul_le_mul_of_nonneg_left Hol (by norm_num : (0:ℝ)≤2)
    nlinarith only [J,K,sq_nonneg (2*v a t-I t*b)]
  change Integrable q (μ.prod (volume.restrict (Ioc s₀ (s₀+1)))) at Q
  change Integrable (fun a=>(r a)^2) (μ.prod (volume.restrict (Ioi s₀))) at R
  have area : (volume : Measure ℝ).real (Ioc s₀ (s₀+1))=1 := by
    simp [measureReal_def,Real.volume_Ioc]
  have D : ∀ᵐ a ∂μ,c≤2*(∫ t in Ioc s₀ (s₀+1),q (a,t))+
      (2*C)*(∫ l in Ioi s₀,(r (a,l))^2) := by
    filter_upwards [Q.prod_right_ae,R.prod_right_ae] with a Aq Ar
    have I₂ : IntegrableOn (fun t=>2*q (a,t)+(2*C)*(∫ l in Ioi s₀,(r (a,l))^2)) (Ioc s₀ (s₀+1)) :=
      (Aq.const_mul 2).add ((intervalIntegrable_const (a:=s₀) (b:=s₀+1)).1)
    have S := setIntegral_mono_on ((intervalIntegrable_const (a:=s₀) (b:=s₀+1)).1) I₂
      measurableSet_Ioc (trueRead a Ar)
    rw [integral_add (Aq.const_mul 2) ((intervalIntegrable_const (a:=s₀) (b:=s₀+1)).1),integral_const_mul] at S
    simpa only [setIntegral_const,area,smul_eq_mul,one_mul] using S
  have E := integral_mono_ae (integrable_const c)
    ((Q.integral_prod_left.const_mul 2).add (R.integral_prod_left.const_mul (2*C))) D
  change (∫ a : Y,c ∂μ)≤∫ a : Y,2*(∫ t in Ioc s₀ (s₀+1),q (a,t))+
    (2*C)*(∫ l in Ioi s₀,(r (a,l))^2) ∂μ at E
  rw [integral_add (Q.integral_prod_left.const_mul 2) (R.integral_prod_left.const_mul (2*C)),
    integral_const_mul,integral_const_mul,←integral_prod _ Q,←integral_prod _ R] at E
  change c*μ.real univ≤_ 
  have eq : (2*C)=Real.exp (2*M)/2 := by unfold C; ring
  simpa only [integral_const,smul_eq_mul,mul_comm (μ.real univ) c,eq] using E

#print axioms actual_growing_ray_inverse_factor_lower
#print axioms actual_growing_fixed_ray_regularizer_has_prescribed_endpoint
#print axioms actual_growing_true_radial_annulus_lower
end
end EMClassification.Tod3.SpinEnd