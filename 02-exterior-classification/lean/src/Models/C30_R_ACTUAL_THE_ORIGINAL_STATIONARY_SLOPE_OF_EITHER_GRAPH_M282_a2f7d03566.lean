import TOD2_FORWARD_KN_ACTUAL_THE_GENUINE_HORIZONTAL_SHIFT_COVECTOR_AND_SPATIAL_METRIC_ON_A_PHYSICAL_FINITE_FACE_HAVE_AN_EXACT_CLOCK_FREE_TWO_TANGENT_HF4EBA116D9_M100
import TOD2_FORWARD_KN_ACTUAL_THE_ORIGINAL_END_GAUSS_METRIC_GIVES_A_FRAME_FREE_CAUCHY_BOUND_FOR_THE_SAME_AXIAL_SCALAR_FROM_THE_PHYSICAL_KILLING_NORM_M51
/-! The stationary quotient eliminates the unknown slope of the true section.
The complete true rotation budget yields |ξ(v)|² ≤ h(v,v); in any angular or
radial direction the rank error is therefore of one higher order at infinity.
This recovers the unscaled physical mass factor of h on the genuine old end. -/
namespace EMClassification.Tod3.Recovery
open Set Filter Function Tod4 SpinClifford SpinEnd PairedGeometry StationaryRotation StationaryTransform RestHarmonic
open scoped Topology ContDiff BigOperators Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 10500000
local notation "E" => SpaceTimeModel

theorem kn_actual_the_stationary_quotient_of_the_old_metric_is_exactly_the_same_new_spatial_Gram_plus_its_true_mixed_shift_square_with_no_slope_remaining
    (G:ChartBilinear) (T:E) (clock:E→L[ℝ]ℝ) (δ:ℝ) (δnz:δ≠0) (qn:1+G T T≠0)
    (tc:clock T=1) (v w:E) (vc:clock v=0) (wc:clock w=0) (sy:∀a b,G a b=G b a):
    let f:ℝ:= -(G T T)
    let B:=knActualOriginalSectionTransformedMetricCLM G T clock δ
    f*B v w+δ*(B T v*B T w)=δ*(f*G v w+G T v*G T w):=by
  intro f B
  have a:=kn_actual_the_original_clock_free_finite_face_rank_simultaneously_gives_the_true_shift_covector_and_all_spatial_metric_entries_on_every_tangent_to_the_same_section_without_any_extension_of_its_four_dimensional_stationary_clock G T clock δ δnz qn tc v w vc wc (sy v T)
  have b:=kn_actual_the_original_clock_free_finite_face_rank_simultaneously_gives_the_true_shift_covector_and_all_spatial_metric_entries_on_every_tangent_to_the_same_section_without_any_extension_of_its_four_dimensional_stationary_clock G T clock δ δnz qn tc w v wc vc (sy w T)
  change f*(knActualOriginalSectionTransformedMetricCLM G T clock δ v w)+δ*(knActualOriginalSectionTransformedMetricCLM G T clock δ T v*knActualOriginalSectionTransformedMetricCLM G T clock δ T w)=_
  rw [a.2.2,a.2.1,b.2.1]
  dsimp only [f]
  field_simp [qn]; ring

theorem kn_actual_the_unit_original_shift_budget_in_its_native_Dirac_frame_bounds_every_genuine_tangent_covector_read_in_any_physical_column
    (h:SpinRealMatrix) (ξ:Tangent) (sy:∀i j,h i j=h j i)
    (hp:∀v:Tangent,v≠0→0<spinPhysicalQuadratic h v)
    (bound:sq3 ((actualSpinFrame h).transpose *ᵥ ξ)≤1) (v:Tangent):
    dot3 v ξ^2≤spinPhysicalQuadratic h v:=by
  let J:=actualSpinFrame h
  have id₁:h⁻¹ *ᵥ (h *ᵥ v)=v:=by
    rw [Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul _ (actual_native_spin_h_det_unit h sy hp),Matrix.one_mulVec]
  have vv:dot3 (J.transpose *ᵥ (h *ᵥ v)) (J.transpose *ᵥ ξ)=dot3 v ξ:=by
    rw [actual_recovery_same_g_inverse_pair_reads_true_frame h (h *ᵥ v) ξ sy hp,id₁]
    simp only [Fin.sum_univ_three,dot3]
  have hh:sq3 (J.transpose *ᵥ (h *ᵥ v))=spinPhysicalQuadratic h v:=by
    change dot3 (J.transpose *ᵥ (h *ᵥ v)) (J.transpose *ᵥ (h *ᵥ v))=_
    rw [actual_recovery_same_g_inverse_pair_reads_true_frame h (h *ᵥ v) (h *ᵥ v) sy hp,id₁,actual_spin_physical_quadratic_reads_dot_mulVec]
    simp only [Fin.sum_univ_three,dot3]
  have p:0≤spinPhysicalQuadratic h v:=by
    by_cases z:v=0
    · simp [z,spinPhysicalQuadratic]
    · exact (hp v z).le
  have cs:=dotEuclidean_cauchy (J.transpose *ᵥ (h *ᵥ v)) (J.transpose *ᵥ ξ)
  rw [vv,hh] at cs
  exact cs.trans ((mul_le_mul_of_nonneg_left bound p).trans_eq (mul_one _))

theorem kn_actual_the_same_true_original_ADM_stationary_quotient_and_Ernst_monopole_force_the_entire_unscaled_horizontal_metric_ray_limit_without_a_separate_bound_on_the_slope_of_the_original_section
    (G:ℝ→ChartBilinear) (T:ℝ→E) (clock:ℝ→E→L[ℝ]ℝ) (V:ℝ→Ix3→E) (U:ℝ→ℂ) (μ:ℝ)
    (mass:Tendsto (fun r:ℝ=>(r:ℂ)*U r) atTop (𝓝 (μ:ℂ)))
    (realFields:∀ᶠr:ℝ in atTop,Complex.normSq (U r)≠0 ∧ 1+G r (T r) (T r)≠0 ∧ clock r (T r)=1 ∧ (∀i,clock r (V r i)=0) ∧ ∀a b,G r a b=G r b a):
    let f:=fun r=> -(G r (T r) (T r))
    let δ:=fun r=>Complex.normSq (U r)
    let γ:=fun (r:ℝ) (i j:Ix3)=>f r*G r (V r i) (V r j)+G r (T r) (V r i)*G r (T r) (V r j)
    let B:=fun r=>knActualOriginalSectionTransformedMetricCLM (G r) (T r) (clock r) (δ r)
    let h:=fun (r:ℝ)(i j:Ix3)=>B r (V r i) (V r j)
    let ξ:=fun (r:ℝ)(i:Ix3)=>B r (T r) (V r i)
    Tendsto f atTop (𝓝 1) → Tendsto γ atTop (𝓝 (1:SpinRealMatrix)) →
    (∀ᶠr:ℝ in atTop,∀i:Ix3,(ξ r i)^2≤h r i i) →
    (∀i:Ix3,Tendsto (fun r=>ξ r i) atTop (𝓝 0)) ∧
    Tendsto (fun r:ℝ=>r^2 • (h r:SpinRealMatrix)) atTop (𝓝 (μ^2 • (1:SpinRealMatrix))):=by
  intro f δ γ B h ξ fone gram budget
  have scaled:Tendsto (fun r:ℝ=>r^2*δ r) atTop (𝓝 (μ^2)):=by
    have l:=Complex.continuous_normSq.continuousAt.tendsto.comp mass
    change Tendsto (fun r:ℝ=>Complex.normSq ((r:ℂ)*U r)) atTop (𝓝 (Complex.normSq (μ:ℂ))) at l
    simpa only [δ,Complex.normSq_mul,Complex.normSq_ofReal,pow_two] using l
  have small:Tendsto δ atTop (𝓝 0):=by
    have lim:=(scaled.mul ((tendsto_inv_atTop_zero (𝕜:=ℝ)).pow 2))
    rw [zero_pow (by decide : (2:ℕ)≠0),mul_zero] at lim
    apply lim.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with r rp
    change r^2*δ r*(r⁻¹)^2=δ r
    field_simp [rp.ne']
  have positive:∀ᶠr:ℝ in atTop,0<f r:=fone.eventually_const_lt (by norm_num : (0:ℝ)<1)
  have ident:∀ᶠr:ℝ in atTop,∀i j:Ix3,f r*h r i j+δ r*(ξ r i*ξ r j)=δ r*γ r i j:=by
    filter_upwards [realFields] with r data i j
    exact kn_actual_the_stationary_quotient_of_the_old_metric_is_exactly_the_same_new_spatial_Gram_plus_its_true_mixed_shift_square_with_no_slope_remaining (G r) (T r) (clock r) (δ r) data.1 data.2.1 data.2.2.1 (V r i) (V r j) (data.2.2.2.1 i) (data.2.2.2.1 j) data.2.2.2.2
  have gc(i j:Ix3):Tendsto (fun r=>γ r i j) atTop (𝓝 ((1:SpinRealMatrix) i j)):=tendsto_pi_nhds.mp (tendsto_pi_nhds.mp gram i) j
  have vanish(i:Ix3):Tendsto (fun r=>ξ r i) atTop (𝓝 0):=by
    have top:Tendsto (fun r=>δ r*γ r i i/f r) atTop (𝓝 0):=by
      have d:=(small.mul (gc i i)).div fone (by norm_num : (1:ℝ)≠0)
      change Tendsto (fun r:ℝ=>δ r*γ r i i/f r) atTop (𝓝 (0*((1:SpinRealMatrix) i i)/1)) at d
      simpa only [zero_mul,zero_div] using d
    have s:Tendsto (fun r=>(ξ r i)^2) atTop (𝓝 0):=by
      apply squeeze_zero' (Eventually.of_forall (fun _=>sq_nonneg _)) ?_ top
      filter_upwards [positive,budget,ident] with r rp bp idr
      apply (bp i).trans
      apply (le_div_iff₀ rp).mpr
      have e:=idr i i
      have z:0≤δ r*(ξ r i*ξ r i):=mul_nonneg (Complex.normSq_nonneg _) (mul_self_nonneg _)
      linarith only [e,z]
    have a:=Real.continuous_sqrt.continuousAt.tendsto.comp s
    change Tendsto (fun r:ℝ=>Real.sqrt ((ξ r i)^2)) atTop (𝓝 (Real.sqrt 0)) at a
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    simpa only [sub_zero,Real.norm_eq_abs,Real.sqrt_sq_eq_abs,Real.sqrt_zero] using a
  refine ⟨vanish,tendsto_pi_nhds.mpr (fun i=>tendsto_pi_nhds.mpr (fun j=>?_))⟩
  have price:=scaled.mul (((gc i j).sub ((vanish i).mul (vanish j))).div fone (by norm_num : (1:ℝ)≠0))
  simp only [mul_zero,sub_zero,div_one] at price
  apply price.congr'
  filter_upwards [positive,ident] with r rp ids
  change r^2*δ r*((γ r i j-ξ r i*ξ r j)/f r)=r^2*h r i j
  have q:δ r*(γ r i j-ξ r i*ξ r j)=f r*h r i j:=by
    rw [mul_sub];linarith only [ids i j]
  rw [show r^2*δ r*((γ r i j-ξ r i*ξ r j)/f r)=r^2*(δ r*(γ r i j-ξ r i*ξ r j))/f r by ring,q]
  field_simp [rp.ne']

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_the_stationary_quotient_of_the_old_metric_is_exactly_the_same_new_spatial_Gram_plus_its_true_mixed_shift_square_with_no_slope_remaining
#print axioms EMClassification.Tod3.Recovery.kn_actual_the_unit_original_shift_budget_in_its_native_Dirac_frame_bounds_every_genuine_tangent_covector_read_in_any_physical_column
#print axioms EMClassification.Tod3.Recovery.kn_actual_the_same_true_original_ADM_stationary_quotient_and_Ernst_monopole_force_the_entire_unscaled_horizontal_metric_ray_limit_without_a_separate_bound_on_the_slope_of_the_original_section
