import integration_tod3.SpinActualOuterScaledMetricFrameBounds

/-! Preliminary same-graph slope decay from the actual two lapse
ratios. No absolute boundedness of m−Λ, and no suppression of
permitted logarithms, is used. -/
namespace EMClassification.Tod3.SpinEnd
open Set Filter Function Matrix Tod4 SpinClifford RestHarmonic SwitchedFlux PairedGeometry
open scoped Topology BigOperators Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 7000000

theorem actual_spin_outer_weak_pressure_slope_from_same_lapse_ratio
    {X : Type*} {l : Filter X} (r Λ N w q : X→ℝ)
    (Λr : Tendsto (fun x=>Λ x/r x) l (𝓝 1))
    (Nr : Tendsto (fun x=>N x/r x) l (𝓝 1))
    (rel : ∀ᶠ x in l,N x=Λ x*w x ∧ (1-q x)*w x^2=1) :
    Tendsto q l (𝓝 0) := by
  have W := Nr.div Λr (one_ne_zero : (1:ℝ)≠0)
  simp only [div_one] at W
  have W' : Tendsto w l (𝓝 1) := by
    apply W.congr'
    filter_upwards [rel,Λr.eventually_ne (one_ne_zero : (1:ℝ)≠0)] with x h n
    have r₀ : r x≠0 := fun E=>n (by rw [E,div_zero])
    have Λ₀ : Λ x≠0 := fun E=>n (by rw [E,zero_div])
    change (N x/r x)/(Λ x/r x)=w x
    rw [h.1]
    field_simp [r₀,Λ₀]
  have Q := (W'.pow 2).inv₀ (by norm_num : (1:ℝ)^2≠0)
  simp only [one_pow,inv_one] at Q
  have P := Q.const_sub (1:ℝ)
  simp only [sub_self] at P
  apply P.congr'
  filter_upwards [rel,W'.eventually_ne (one_ne_zero : (1:ℝ)≠0)] with x h w₀
  field_simp [w₀]
  linear_combination h.2

theorem actual_spin_outer_same_G_raised_covector_component_bound
    (G : Matrix Ix3 Ix3 ℝ) (V v : V3) (k : Ix3)
    (sym : ∀ i j,G i j=G j i)
    (pos : ∀ W : V3,W≠0→0<spinPhysicalQuadratic G W)
    (raise : G.mulVec v=V) :
    (V k)^2≤G k k*dot3 V v := by
  classical
  let C := actualSpinCoframe G
  let E : V3 := Pi.single k 1
  have H : C.transpose*C=G := (actual_spin_coframe_gram_positive G sym pos).1
  have vE : dot3 (C.mulVec v) (C.mulVec E)=V k := by
    rw [←actual_spin_transpose_pairing_mulVec,Matrix.mulVec_mulVec,H,raise]
    fin_cases k <;> simp [E,dot3]
  have HE : sq3 (C.mulVec E)=G k k := by
    rw [actual_spin_physical_frame_norm_same_metric G E sym pos]
    fin_cases k <;> simp [E,spinPhysicalQuadratic,Pi.single_apply]
  have HV : sq3 (C.mulVec v)=dot3 V v := by
    rw [actual_spin_physical_frame_norm_same_metric G v sym pos,
      actual_spin_physical_quadratic_reads_dot_mulVec,raise]
    unfold dot3
    ring
  have J := dotEuclidean_cauchy (C.mulVec v) (C.mulVec E)
  rw [vE,HV,HE,mul_comm] at J
  exact J

theorem actual_spin_outer_same_rescaled_covector_slope_small
    {X : Type*} {l : Filter X} (r Λ N w : X→ℝ) (G γ : X→Matrix Ix3 Ix3 ℝ) (V v : X→V3)
    (rp : ∀ᶠ x in l,0<r x)
    (Λr : Tendsto (fun x=>Λ x/r x) l (𝓝 1))
    (Nr : Tendsto (fun x=>N x/r x) l (𝓝 1)) (g : Tendsto γ l (𝓝 1))
    (rel : ∀ᶠ x in l,N x=Λ x*w x ∧ (1-dot3 (V x) (v x))*w x^2=1)
    (geometry : ∀ᶠ x in l, (∀ i j,G x i j=G x j i) ∧
      (∀ W : V3,W≠0→0<spinPhysicalQuadratic (G x) W) ∧
      (G x).mulVec (v x)=V x ∧ (∀ i j,Λ x^2*G x i j=γ x i j)) :
    ∀ k,Tendsto (fun x=>r x*V x k) l (𝓝 0) := by
  intro k
  have q := actual_spin_outer_weak_pressure_slope_from_same_lapse_ratio r Λ N w _ Λr Nr rel
  have Λι := Λr.inv₀ (one_ne_zero : (1:ℝ)≠0)
  simp only [inv_one] at Λι
  have γk := (tendsto_pi_nhds.mp ((tendsto_pi_nhds.mp g) k)) k
  have H := ((Λι.pow 2).mul γk).mul q
  simp only [one_pow,one_mul,mul_zero] at H
  have W : Tendsto (fun x=>(r x*V x k)^2) l (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun x=>sq_nonneg _) ?_ H
    filter_upwards [geometry,rp,Λr.eventually_ne (one_ne_zero : (1:ℝ)≠0)] with x Gx r₀ Λ₀
    have J := actual_spin_outer_same_G_raised_covector_component_bound _ _ _ k Gx.1 Gx.2.1 Gx.2.2.1
    have A : Λ x≠0 := fun E=>Λ₀ (by rw [E,zero_div])
    have p := mul_le_mul_of_nonneg_left J (sq_nonneg (r x))
    have E : (Λ x/r x)⁻¹^2*γ x k k*dot3 (V x) (v x)=
      r x^2*G x k k*dot3 (V x) (v x) := by
      rw [←Gx.2.2.2 k k]
      field_simp [A,r₀.ne']
    change (r x*V x k)^2≤_
    rw [mul_pow,E,mul_assoc]
    exact p
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have Q := W.sqrt
  simpa only [Real.sqrt_zero,Real.sqrt_sq_eq_abs,sub_zero,Real.norm_eq_abs] using Q

#print axioms actual_spin_outer_weak_pressure_slope_from_same_lapse_ratio
#print axioms actual_spin_outer_same_G_raised_covector_component_bound
#print axioms actual_spin_outer_same_rescaled_covector_slope_small
end
end EMClassification.Tod3.SpinEnd