import integration_tod3.RestActualStationaryAnnularTransport
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! The actual physical stationary chart C¹ fall-off on its
native end supplies the same C² fall-off, with one large cut
and one common constant for all eighteen field slots. -/
namespace EMClassification.Tod3.RestHarmonic
open Set Filter Metric Tod4
open scoped Topology BigOperators ContDiff
noncomputable section
set_option autoImplicit false

theorem rest_actual_far_physical_Hessian_from_same_C1
    {V : Set SpaceTimeModel} (C : RestActualStationaryChart V)
    (τ b A R₀ : ℝ) (b0 : 0<b) (A0 : 0≤A)
    (outer : ∀ x : SpaceModel,R₀<‖x‖ → restTimeWrittenSlice τ x∈V)
    (hU : ∀ x : SpaceModel,R₀<‖x‖→∀ k,|C.state τ k x|≤A*‖x‖^(-b))
    (hD : ∀ x : SpaceModel,R₀<‖x‖→∀ k a,|graphDir (endUnitAxis a) (C.state τ k) x|≤A*‖x‖^(-b-1)) :
    ∃ T,∃ K≥0,∀ x : SpaceModel,T≤‖x‖→∀ k a d,
      |graphCoreHessian (C.state τ k) x a d|≤K*‖x‖^(-b-2) := by
  obtain ⟨ε,ε0,C₀,C₀0,L⟩ := rest_actual_normalized_annular_Hessian_from_same_C1
    C.orientation (1/2) (by norm_num) (by norm_num)
  let small (r : ℝ) := A*(r/2)^(-b)
  have htop : Tendsto (fun r : ℝ=>r/2) atTop atTop := by
    apply Filter.tendsto_atTop.2
    intro t
    filter_upwards [eventually_ge_atTop (2*t)] with r hr
    linarith only [hr]
  have zsmall : Tendsto small atTop (𝓝 0) := by
    simpa only [Function.comp_def,mul_zero] using
      ((_root_.tendsto_rpow_neg_atTop b0).comp htop).const_mul A
  obtain ⟨N,Nsmall⟩ := eventually_atTop.1 (zsmall (Iio_mem_nhds ε0))
  let T := max N (4*(max R₀ 1))
  let K := 16*C₀*A*(2:ℝ)^b
  have K0 : 0≤K := by unfold K; positivity
  refine ⟨T,K,K0,?_⟩
  intro x hx k a d
  let r := ‖x‖
  let R := r/4
  let φ := restScaledAnnularMap x R
  let W := C.state τ
  let u (j : RestPhysicalComponent) := restUncenteredAnnularScalar (W j) x R
  have r4 : 4≤r := by
    have H := (le_max_right N (4*max R₀ 1)).trans hx
    have J := le_max_right R₀ 1
    linarith only [H,J]
  have r0 : 0<r := (by norm_num : (0:ℝ)<4).trans_le r4
  have R0 : 0<R := div_pos r0 (by norm_num)
  have rO : R₀<r/2 := by
    have H := (le_max_right N (4*max R₀ 1)).trans hx
    have J := le_max_left R₀ 1
    have P := le_max_right R₀ 1
    linarith only [H,J,P]
  have far (y : SpaceModel) (hy : y∈ball (0:SpaceModel) 2) : r/2≤‖φ y‖ := by
    have H : ‖y‖<2 := by simpa only [dist_zero_right] using mem_ball.mp hy
    have D : ‖φ y-x‖=R*‖y‖ := by
      change ‖x+R • y-x‖=_
      rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_nonneg R0.le]
    have E : ‖φ y-x‖<r/2 := by
      rw [D]
      have t := mul_lt_mul_of_pos_left H R0
      change (r/4)*‖y‖<(r/4)*2 at t
      change (r/4)*‖y‖<_
      linarith only [t]
    have H' := norm_add_le (x-φ y) (φ y)
    rw [sub_add_cancel,norm_sub_rev] at H'
    change r≤_ at H'
    linarith only [E,H']
  let X := (restTimeWrittenSlice τ) ⁻¹' V
  have XO : IsOpen X := C.isOpen.preimage (rest_true_time_slice_continuous τ)
  have farV (y : SpaceModel) (hy : y∈ball (0:SpaceModel) 2) : φ y∈X :=
    outer (φ y) (rO.trans_le (far y hy))
  have Cw (i : RestPhysicalComponent) := rest_original_stationary_state_smooth C τ i X (fun _ ht=>ht)
  have cw (i : RestPhysicalComponent) (y : SpaceModel) (hy : y∈X) :
      ContDiffAt ℝ ∞ (W i) y := (Cw i y hy).contDiffAt (XO.mem_nhds hy)
  have O (y : SpaceModel) (hy : y∈ball (0:SpaceModel) 1) : y∈ball (0:SpaceModel) 2 :=
    ball_subset_ball (by norm_num) hy
  have Aε : small r≤ε := (Nsmall r ((le_max_left _ _).trans hx)).le
  have A' : 0≤small r := by unfold small; positivity
  have c (i : RestPhysicalComponent) : ContDiffOn ℝ 2 (u i) (ball (0:SpaceModel) 2) :=
    ((Cw i).comp (rest_actual_scaled_annular_map_contDiff x R).contDiffOn farV).of_le (by simp)
  have F (y : SpaceModel) (hy : y∈ball (0:SpaceModel) 1) :
      (restActualAnnularStateMetric u y).transpose=restActualAnnularStateMetric u y := by
    have E : restActualAnnularStateMetric u y=C.metric (restTimeWrittenSlice τ (φ y)) :=
      rest_original_stationary_metric_is_same_state C τ (φ y)
    rw [E,C.symmetric]
  have price (i : RestPhysicalComponent) (y : SpaceModel) (hy : y∈ball (0:SpaceModel) 1) :
      |u i y|≤small r := by
    have H := far y (O y hy)
    refine (hU (φ y) (rO.trans_le H) i).trans ?_
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos (half_pos r0) H (neg_nonpos.mpr b0.le)) A0
  have priceD (i : RestPhysicalComponent) (y : SpaceModel) (hy : y∈ball (0:SpaceModel) 1) (j : Ix3) :
      |graphDir (endUnitAxis j) (u i) y|≤small r := by
    have H := far y (O y hy)
    have D := rest_actual_uncentered_annular_direction (W i) x y (endUnitAxis j) R
      ((cw i (φ y) (farV y (O y hy))).differentiableAt (by simp))
    change graphDir (endUnitAxis j) (u i) y=R*graphDir (endUnitAxis j) (W i) (φ y) at D
    rw [D,abs_mul,abs_of_pos R0]
    have j1 := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos (half_pos r0) H (by linarith only [b0] : -b-1≤0)) A0
    refine (mul_le_mul_of_nonneg_left ((hD (φ y) (rO.trans_le H) i j).trans j1) R0.le).trans ?_
    have Q : (r/2)^(-b-1)=(r/2)^(-b)*(r/2)⁻¹ := by
      rw [←Real.rpow_neg_one,←Real.rpow_add (half_pos r0),sub_eq_add_neg]
    rw [Q]
    have j2 : R*(A*((r/2)^(-b)*(r/2)⁻¹))=small r/2 := by
      unfold R small
      field_simp [r0.ne']
      ring
    rw [j2]
    linarith only [A']
  have P := L 0 u (small r) A' Aε c F price priceD
    (fun i y hy=>rest_actual_affine_native_principal_and_source C τ x y R (farV y (O y hy)) i)
    0 (mem_ball_self (by norm_num))
  have Hk : |graphCoreHessian (u k) 0 a d|≤restCombinedFieldHessianSize u 0 := by
    have J (i : RestPhysicalComponent) : 0≤actualGraphFullHessianSize (u i) 0 := by
      unfold actualGraphFullHessianSize
      exact Finset.sum_nonneg (fun _ _=>Finset.sum_nonneg (fun _ _=>abs_nonneg _))
    exact (actualGraph_fullHessian_size_bounds_slot (u k) 0 a d).trans
      (Finset.single_le_sum (fun i _=>J i) (Finset.mem_univ k))
  have φ0 : φ 0=x := by simp [φ,restScaledAnnularMap]
  have H := rest_actual_uncentered_annular_Hessian (W k) x 0 R
    ((cw k (φ 0) (farV 0 (mem_ball_self (by norm_num)))).of_le (by simp))
    ((XO.eventually_mem (farV 0 (mem_ball_self (by norm_num)))).mono
      (fun y hy=>(cw k y hy).differentiableAt (by simp))) a d
  change graphCoreHessian (u k) 0 a d=R^2*graphCoreHessian (W k) (φ 0) a d at H
  rw [φ0] at H
  have B := Hk.trans P
  rw [H,abs_mul,abs_of_nonneg (sq_nonneg _)] at B
  have Eq : C₀*small r/R^2=K*r^(-b-2) := by
    have p : (r/2)^(-b)=(2:ℝ)^b*r^(-b) := by
      rw [Real.div_rpow r0.le (by norm_num : (0:ℝ)≤2),Real.rpow_neg (by norm_num : (0:ℝ)≤2),
        div_inv_eq_mul,mul_comm]
    have p₂ : r^(-b-2)=r^(-b)*(r^2)⁻¹ := by
      rw [←Real.rpow_natCast,←Real.rpow_neg r0.le,←Real.rpow_add r0,sub_eq_add_neg]
      norm_num
    unfold small R K
    rw [p,p₂]
    field_simp [r0.ne']
    ring
  rw [←Eq]
  exact (le_div_iff₀ (sq_pos_of_pos R0)).mpr (by linarith only [B])

#print axioms rest_actual_far_physical_Hessian_from_same_C1
end
end EMClassification.Tod3.RestHarmonic