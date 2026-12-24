import C30RTod5ARealSmallExtremeHeightAndItsOwnUniformHolderSlopeGiveTheSameFirstJetWithoutEqualSecondDerivatives

namespace EMClassification.Tod4
open Set Filter Function Metric ContinuousLinearMap
open Tod3.ChartCovariance Tod3.SpinClifford
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "V" => SpaceModel

/-- For the same physical fixed-alpha roof, the small-height bound
and the genuine first Hölder slopes give uniform vanishing of all
three original graph columns on a strictly interior room. There is
no assumption of a bound on a separate second graph derivative. -/
theorem c30rTod5_the_same_small_extreme_height_and_its_own_true_uniform_holder_slopes_make_all_its_native_first_columns_vanish_uniformly
    (v:ℝ→V→ℝ)(p:V)(U:Set V)(Uo:IsOpen U)(r η C β:ℝ)
    (rp:0<r)(ηp:0<η)(C0:0≤C)(βp:0<β)(ku:closedBall p r⊆U)
    (vr:∀ε∈Ioo (0:ℝ) η,ContDiffOn ℝ ∞ (v ε) U)
    (small:∀m>0,∃ε₀>0,∀ε∈Ioo (0:ℝ) ε₀,∀x∈closedBall p r,|v ε x|≤m)
    (hold:∀ε∈Ioo (0:ℝ) η,∀x∈closedBall p r,∀y∈closedBall p r,∀i:Ix3,
      |fderiv ℝ (v ε) x (endUnitAxis i)-fderiv ℝ (v ε) y (endUnitAxis i)|≤C*(dist x y)^β):
    ∀d>0,∃ε₀>0,∀ε∈Ioo (0:ℝ) ε₀,∀x∈closedBall p (r/2),∀i:Ix3,
      |fderiv ℝ (v ε) x (endUnitAxis i)|≤d:=by
  intro d dp
  let A:=1+∑i:Ix3,‖endUnitAxis i‖
  have A1:1≤A:=le_add_of_nonneg_right (Finset.sum_nonneg (fun i _=>norm_nonneg _))
  have Ap:0<A:=zero_lt_one.trans_le A1
  have a(i:Ix3):‖endUnitAxis i‖≤A:=
    (Finset.single_le_sum (fun j _=>norm_nonneg (endUnitAxis j)) (Finset.mem_univ i)).trans
      (le_add_of_nonneg_left zero_le_one)
  let K:=C*A^β
  have K0:0≤K:=mul_nonneg C0 (Real.rpow_nonneg Ap.le _)
  let b:=d/(4*(K+1))
  have bp:0<b:=div_pos dp (mul_pos (by norm_num) (by linarith only [K0]))
  let τ:=min (r/(2*A)) (b^(β⁻¹))
  have τp:0<τ:=lt_min (div_pos rp (mul_pos (by norm_num) Ap)) (Real.rpow_pos_of_pos bp _)
  have τA:τ*A≤r/2:=by
    have H:(τ*(2*A))≤r:=(le_div_iff₀ (mul_pos (by norm_num) Ap)).mp (min_le_left _ _)
    nlinarith only [H]
  have τb:τ^β≤b:=by
    calc
      _≤(b^(β⁻¹))^β:=Real.rpow_le_rpow τp.le (min_le_right _ _) βp.le
      _=b:=by rw [←Real.rpow_mul bp.le,inv_mul_cancel₀ βp.ne',Real.rpow_one]
  let m:=d*τ/8
  have mp:0<m:=div_pos (mul_pos dp τp) (by norm_num)
  obtain ⟨ε₀,ε₀p,h⟩:=small m mp
  refine ⟨min η ε₀,lt_min ηp ε₀p,?_⟩
  intro ε ep x hx i
  let e:=endUnitAxis i
  let l:ℝ→V:=fun s=>x+s • e
  let f:=v ε∘l
  have eη:ε∈Ioo (0:ℝ) η:=⟨ep.1,ep.2.trans_le (min_le_left _ _)⟩
  have eε:ε∈Ioo (0:ℝ) ε₀:=⟨ep.1,ep.2.trans_le (min_le_right _ _)⟩
  have xK:x∈closedBall p r:=closedBall_subset_closedBall (half_le_self rp.le) hx
  have lC:Continuous l:=continuous_const.add (continuous_id.smul continuous_const)
  have distx(s:ℝ)(s0:0≤s):dist (l s) x=s*‖e‖:=by
    rw [dist_eq_norm]
    change ‖x+s • e-x‖=_
    rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_nonneg s0]
  have lK:MapsTo l (Icc (0:ℝ) τ) (closedBall p r):=by
    intro s hs
    have d:=dist_triangle (l s) x p
    rw [distx s hs.1] at d
    have s0:s*‖e‖≤r/2:=(mul_le_mul hs.2 (a i) (norm_nonneg _) τp.le).trans τA
    exact mem_closedBall.mpr (by linarith only [d,s0,mem_closedBall.mp hx])
  have vC:ContinuousOn f (Icc 0 τ):=
    (vr ε eη).continuousOn.comp lC.continuousOn (fun s hs=>ku (lK hs))
  have readD(s:ℝ)(hs:s∈Ioo (0:ℝ) τ):HasDerivAt f (fderiv ℝ (v ε) (l s) e) s:=by
    have d:HasDerivAt l e s:=by
      simpa only [l,id_eq,one_smul] using (((hasDerivAt_id s).smul_const e).const_add x)
    have D:HasFDerivAt (v ε) (fderiv ℝ (v ε) (l s)) (l s):=
      (((vr ε eη).contDiffAt (Uo.mem_nhds (ku (lK (Ioo_subset_Icc_self hs))))).differentiableAt (by simp)).hasFDerivAt
    exact D.comp_hasDerivAt s d
  have DV:DifferentiableOn ℝ f (Ioo 0 τ):=fun s hs=>(readD s hs).differentiableAt.differentiableWithinAt
  have hh(s:ℝ)(hs:s∈Ioo (0:ℝ) τ):
      |deriv f s-fderiv ℝ (v ε) x e|≤K*s^β:=by
    rw [(readD s hs).deriv]
    have h₁:=hold ε eη (l s) (lK (Ioo_subset_Icc_self hs)) x xK i
    rw [distx s hs.1.le] at h₁
    apply h₁.trans
    calc
      _≤C*(s*A)^β:=mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (mul_nonneg hs.1.le (norm_nonneg _))
          (mul_le_mul_of_nonneg_left (a i) hs.1.le) βp.le) C0
      _=K*s^β:=by rw [Real.mul_rpow hs.1.le Ap.le];dsimp only [K];ring
  have price:=c30rTod5_a_real_normalized_height_on_its_fixed_buffer_and_its_own_holder_row_bound_the_same_central_slope
    f τ m K β (fderiv ℝ (v ε) x e) τp K0 βp.le vC DV (fun s hs=>h ε eε (l s) (lK hs)) hh
  have kτ:K*τ^β≤d/4:=by
    have bb:b*(4*(K+1))=d:=(div_mul_cancel₀ _ (by positivity))
    have h:=mul_le_mul_of_nonneg_left τb K0
    have b0:=bp.le
    nlinarith only [bb,h,b0]
  have mτ:2*m/τ=d/4:=by dsimp only [m];field_simp [τp.ne'] <;> ring
  rw [mτ] at price
  linarith only [price,kτ,dp]

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_same_small_extreme_height_and_its_own_true_uniform_holder_slopes_make_all_its_native_first_columns_vanish_uniformly
