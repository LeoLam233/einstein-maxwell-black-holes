import integration_tod3.SpinBoundaryEnergyActual
import integration_tod3.SpinActualNativePointwiseNull

/-! C30R's distinguished growing rim cancellation at exactly the
same longitudinal direction as the physical height cutoff.
The direction need not be unit; a uniform upper bound for its
true h-length suffices. Neither of the two growing traces is
assumed bounded separately. -/
namespace EMClassification.Tod3.SpinRigidity
open Set Filter Function MeasureTheory PairedGeometry SpinClifford SpinRegularization
open scoped Topology BigOperators
noncomputable section
set_option autoImplicit false

theorem actual_growing_fourth_root_squared_error
    (L τ : ℝ) (L₀ : 0<L) :
    0≤(f (L^2) τ)^2-L ∧ (f (L^2) τ)^2-L≤τ^2/L := by
  rw [source_f_square]
  let B := Real.sqrt (L^2+τ^2)
  have Lb : L≤B := Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg τ))
  have E : B^2=L^2+τ^2 := Real.sq_sqrt (add_nonneg (sq_nonneg L) (sq_nonneg τ))
  change 0≤B-L ∧ B-L≤τ^2/L
  refine ⟨sub_nonneg.mpr Lb,(le_div_iff₀ L₀).2 ?_⟩
  have P := mul_le_mul_of_nonneg_left Lb (sub_nonneg.mpr Lb)
  nlinarith only [E,P]

theorem actual_growing_Dirac_current_in_bounded_height_direction
    (z Dz : Spin) (d : Tangent) (τ B : ℝ) (τ₀ : 0<τ) (B₀ : 0≤B)
    (hd : dot d d≤B^2) :
    |hRe (clV d Dz) z / (f (sqSpin z) τ)^2|≤ B*Real.sqrt (sqSpin Dz) := by
  have U₀ : 0≤sqSpin z := actual_sqSpin_nonneg _
  have V₀ : 0≤sqSpin Dz := actual_sqSpin_nonneg _
  have Fp := source_f_positive U₀ τ₀
  have C := actual_Hermitian_cauchy_sq (clV d Dz) z
  rw [paired_clifford_norm] at C
  have E : (hRe (clV d Dz) z)^2≤B^2*sqSpin Dz*sqSpin z :=
    C.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hd V₀) U₀)
  have F : |hRe (clV d Dz) z|≤B*Real.sqrt (sqSpin Dz)*Real.sqrt (sqSpin z) := by
    have hp : 0≤B*Real.sqrt (sqSpin Dz)*Real.sqrt (sqSpin z) :=
      mul_nonneg (mul_nonneg B₀ (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
    apply (sq_le_sq₀ (abs_nonneg _) hp).1
    rw [sq_abs,mul_pow,mul_pow,Real.sq_sqrt V₀,Real.sq_sqrt U₀]
    exact E
  rw [abs_div,abs_of_nonneg (sq_nonneg (f (sqSpin z) τ))]
  apply (div_le_iff₀ (sq_pos_of_pos Fp)).2
  have U : Real.sqrt (sqSpin z)≤(f (sqSpin z) τ)^2 := by
    rw [source_f_square]
    exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
  exact F.trans (mul_le_mul_of_nonneg_left U (mul_nonneg B₀ (Real.sqrt_nonneg _)))

theorem actual_growing_full_height_difference_tends_zero
    {X : Type*} {l : Filter X}
    (L τ U₂ w₂ t EStar Z dL : X→ℝ) (q Dq : X→Spin) (d : X→Tangent)
    (Llim : Tendsto L l atTop)
    (τlim : Tendsto τ l (𝓝 0))
    (wlim : Tendsto w₂ l (𝓝 0))
    (tbound : ∀ᶠ x in l,t x≤4/5)
    (wn : ∀ᶠ x in l,0≤w₂ x)
    (trace : ∀ᶠ x in l,sqSpin (q x)=(L x)^2 ∧ U₂ x=(f ((L x)^2) (τ x))^2)
    (τpos : ∀ᶠ x in l,0<τ x)
    (C C' B H : ℝ) (B₀ : 0≤B)
    (Eplus : ∀ᶠ x in l,|EStar x-Z x/2|≤C)
    (Eminus : ∀ᶠ x in l,|EStar x+Z x/2|≤C')
    (Dlog : ∀ᶠ x in l,|dL x/L x|≤H)
    (Er : Tendsto (fun x=>L x*(EStar x-Z x/2)-dL x) l (𝓝 0))
    (Ds : ∀ᶠ x in l,dot (d x) (d x)≤B^2)
    (Dlim : Tendsto (fun x=>Real.sqrt (sqSpin (Dq x))) l (𝓝 0)) :
    Tendsto (fun x=>pairedNormalFlux (U₂ x) (w₂ x) (t x) (EStar x) (Z x)-
      (1/(f (sqSpin (q x)) (τ x))^2)*
        (2*L x*dL x+2*hRe (clV (d x) (Dq x)) (q x))) l (𝓝 0) := by
  have Lp := Llim.eventually_ge_atTop 1
  have inv := tendsto_inv_atTop_zero.comp Llim
  have tq : Tendsto (fun x=>(τ x)^2/L x) l (𝓝 0) := by
    simpa only [div_eq_mul_inv,Function.comp_apply,zero_pow (by decide : 2≠0),zero_mul] using (τlim.pow 2).mul inv
  have Uerr : Tendsto (fun x=>U₂ x-L x) l (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds tq
    · filter_upwards [Lp,trace] with x h E
      rw [E.2]
      exact (actual_growing_fourth_root_squared_error (L x) (τ x) (zero_lt_one.trans_le h)).1
    · filter_upwards [Lp,trace] with x h E
      rw [E.2]
      exact (actual_growing_fourth_root_squared_error (L x) (τ x) (zero_lt_one.trans_le h)).2
  have Ulim : Tendsto U₂ l atTop := by
    apply tendsto_atTop.mpr
    intro y
    filter_upwards [Llim.eventually_ge_atTop (y+1),
      (Metric.tendsto_nhds.mp Uerr 1 (by norm_num))] with x hx k
    rw [Real.dist_eq,sub_zero,abs_lt] at k
    linarith only [hx,k.1]
  have Uw : ∀ᶠ x in l,0≤U₂ x+w₂ x := by
    filter_upwards [trace,wn] with x P Q
    rw [P.2]
    exact add_nonneg (sq_nonneg _) Q
  have scalar := outer_scalar_trace_cancel Ulim wlim Uw tbound Uerr Eplus Eminus Er
  have reg : Tendsto (fun x=>(1/(f (sqSpin (q x)) (τ x))^2)*(2*L x*dL x)-2*dL x) l (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε e
    have P : Tendsto (fun x=>H*((τ x)^2/L x)) l (𝓝 0) := by simpa only [mul_zero] using tq.const_mul H
    filter_upwards [P (gt_mem_nhds e),Lp,trace,Dlog] with x h L1 R D
    rw [Real.dist_eq,sub_zero,R.1]
    refine (original_growing_regularizer_trace (zero_lt_one.trans_le L1)).trans_lt ?_
    have Lx : 0<L x := zero_lt_one.trans_le L1
    have j : |dL x|≤H*L x := by
      rw [abs_div,abs_of_pos Lx] at D
      exact (div_le_iff₀ Lx).mp D
    have i := mul_le_mul_of_nonneg_left j (sq_nonneg (τ x/L x))
    have id : (τ x/L x)^2*(H*L x)=H*((τ x)^2/L x) := by field_simp [Lx.ne']
    exact (i.trans_eq id).trans_lt h
  have dirac : Tendsto (fun x=>hRe (clV (d x) (Dq x)) (q x)/(f (sqSpin (q x)) (τ x))^2) l (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε e
    have P : Tendsto (fun x=>B*Real.sqrt (sqSpin (Dq x))) l (𝓝 0) := by
      simpa only [mul_zero] using Dlim.const_mul B
    filter_upwards [P (gt_mem_nhds e),τpos,Ds] with x h t0 d0
    rw [Real.dist_eq,sub_zero]
    exact (actual_growing_Dirac_current_in_bounded_height_direction (q x) (Dq x) (d x) (τ x) B t0 B₀ d0).trans_lt h
  have all := (scalar.sub reg).sub (by simpa only [mul_zero] using dirac.const_mul 2)
  simp only [sub_zero] at all
  refine all.congr' (Eventually.of_forall (fun x=>?_))
  ring

#print axioms actual_growing_fourth_root_squared_error
#print axioms actual_growing_Dirac_current_in_bounded_height_direction
#print axioms actual_growing_full_height_difference_tends_zero
end
end EMClassification.Tod3.SpinRigidity