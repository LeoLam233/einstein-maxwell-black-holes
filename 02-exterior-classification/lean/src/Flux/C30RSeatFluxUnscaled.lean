import _native_ldh_flux_15.C30RSeatFluxCartesianRim
import integration_tod3.SpinActualAllFourGenuineMaxwellFirstRowsAndTheStationaryGraphShiftOfTheSameOldSpacetimeGiveTheRightLocalMassScaledNativeComparison

/-! The §7 switch and scalar flux on the original ADM end, in its original
positive mass mu, not by assuming mu = 1, changing the spacetime, or
requiring a new global spatial atlas. -/
namespace EMClassification.Tod3.C30RSeatFlux
open Set Filter Function MeasureTheory Tod4 SpinClifford SwitchedFlux PairedGeometry RestHarmonic SpinEnd EMClassification.PairedFlux
open scoped Topology BigOperators Matrix
noncomputable section
set_option autoImplicit false

theorem local_normalized_arrays_pay_test_current
    {Z₀:Type*} {f:Filter Z₀} (gC:SpatialCov2) (TV ZV:SpaceModel→Tangent) (Er Φ:SpaceModel→ℂ) (β:ℂ) (Λ:SpaceModel→ℝ)
    (S:Z₀→ActualPairSlot) (E X:Z₀→V3) (y:Z₀→SpaceModel) (L:ℝ) (Lp:1≤L)
    (far:Tendsto (fun x=>‖y x‖) f atTop)
    (src:∀ᶠx in f,ActualLocalRealCartesianMaxwellAndErnstRowsAt gC TV ZV Er Φ β Λ (S x) (E x) (X x) (y x) L)
    (v w:Z₀→ℝ) (ν:Z₀→V3)
    (vp:Tendsto (fun x=>(v x)^2-Λ (y x)) f (𝓝 0)) (wp:Tendsto (fun x=>(w x)^2) f (𝓝 0))
    (un:∀ᶠx in f,sq3 (ν x)=1):
    (∀ᶠx in f,(S x).t*((v x)^2+(w x)^2)≤(v x)^2-(w x)^2) ∧
    Tendsto (fun x=>testCurrent (S x) (E x) (X x) (-(actualWeakErnstP Er (y x)).im) (v x) (w x)-
      (2:ℝ) • actualNativeFrameD gC Λ (y x)) f (𝓝 0) := by
  let r:=fun x=>‖y x‖
  let q:=fun x=>actualSpinOuterWeakRimAllowance (r x)
  let η:=fun x=>40*L^2*q x/r x
  let P:=fun z=>(actualWeakErnstP Er z).re
  let b:=fun z=> -(actualWeakErnstP Er z).im
  let a:=fun z=>(actualWeakErnstC Er Φ z).re
  let j:=fun z=>(actualWeakErnstC Er Φ z).im
  let d:=fun F x=>actualNativeFrameD gC F (y x)
  have L0:0≤L:=zero_le_one.trans Lp
  have lap:∀ᶠx in f,0≤Λ (y x) ∧ Λ (y x)≤L*r x:=src.mono (fun x h=>⟨(div_nonneg (norm_nonneg _) (by norm_num : (0:ℝ)≤2)).trans h.lower,h.upper⟩)
  obtain ⟨budget,etaL,smallFlux⟩:=actual_spin_one_explicit_genuine_radius_absorbs_the_weak_graph_loss_the_log_Ernst_prices_and_the_unscaled_two_field_error r (fun x=>Λ (y x)) L Lp far lap
  have lf:Tendsto (fun x=>Λ (y x)) f atTop:=by
    apply tendsto_atTop.mpr
    intro u
    filter_upwards [far.eventually_ge_atTop (2*u),src] with x hr c;linarith only [hr,c.lower]
  have reg:∀ᶠx in f,ActualOriginalSmallTiltUnscaledMaxwellAt (S x) (E x) (X x) (d Λ x) (d P x) (d b x) (d a x) (d j x) (Λ (y x)) (b (y x)) (η x) (18*L):=by
    filter_upwards [src,budget,lf.eventually_ge_atTop 1] with x z B hl
    obtain ⟨hr,qp,qr,lq,slope,half⟩:=B
    obtain ⟨G,γ,V,v,xc,w,wp,unit,inv,gg,raise,vs,graph,shift,lapse,pressure,native⟩:=z.graph.chart
    have r0:0<r x:=zero_lt_one.trans_le hr
    have wpL:0<Λ (y x):=zero_lt_one.trans_le hl
    have u0:0≤L*q x/(r x)^2:=by have Q:=zero_le_one.trans qp;positivity
    have sh:=actual_spin_the_true_graph_slope_bounds_the_normalized_physical_shift_quadratically_without_using_a_lapse_only_comparison (gC (y x)) G γ V v xc (Λ (y x)) w (S x).n (L*q x/(r x)^2) wpL wp u0 unit inv gg raise (fun i=>(vs i).trans slope) graph shift lapse pressure z.sy z.pos
    have mag:5*Λ (y x)*(L*q x/(r x)^2)≤5*L^2*q x/r x:=by
      calc _≤(5*(L*r x))*(L*q x/(r x)^2):=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left z.upper (by norm_num)) u0
           _=_:=by field_simp
    have sh₁:sq3 ((S x).n⁻¹ • X x)≤(5*L^2*q x/r x)^2:=by
      rw [native];exact sh.trans (pow_le_pow_left₀ (by positivity) mag 2)
    exact actual_spin_the_true_ADM_Ernst_prices_and_the_original_weak_graph_tilt_imply_the_complete_native_unscaled_Maxwell_row_budget gC (y x) Er Φ β (S x) (E x) (X x) Λ L (q x) Lp qp hr qr lq z.hdet z.sy z.pos z.inv z.priced half hl z.lower z.lapse z.re z.first z.second z.square z.ljet z.pjet z.bjet z.ajet z.jjet z.shift sh₁ z.maxwell
  have out:=outer_actual_normal_flux S E X (d Λ) (d P) (d b) (d a) (d j) ν
    (fun x=>Λ (y x)) (fun x=>b (y x)) η v w (18*L) (by linarith only [Lp]) lf smallFlux reg vp wp un
  exact ⟨out.1,out.2.1⟩

theorem original_current_under_mass_units (S:ActualPairSlot) (E X:V3) (b v w μ:ℝ):
    testCurrent (actualSpinTheOldPairInOriginalMassUnits μ S) (μ • E) X b v w=
      μ • testCurrent S E X b v w := by
  obtain ⟨t,_,_,es,zs,_⟩:=actual_spin_the_dilated_pair_preserves_the_old_threshold_and_divergence_flux_vectors_and_rescales_only_the_native_first_order_fields S E X b μ
  unfold testCurrent
  rw [t,es,zs,smul_sub,smul_comm μ (2*max (v^2-w^2) (S.t*(v^2+w^2)) : ℝ),
    smul_comm μ (v^2+w^2:ℝ)]

theorem original_positive_mass_ADM_end_gives_the_two_scalar_flux_limits_without_unit_mass
    {V:Type*}{f:Filter V} (gC:SpatialCov2) (TV ZV:SpaceModel→Tangent) (Er Φ:SpaceModel→ℂ) (β:ℂ)
    (Λ:SpaceModel→ℝ) (S:V→ActualPairSlot) (ef X:V→V3) (y:V→SpaceModel) (L μ:ℝ) (Lp:1≤L) (μp:0<μ)
    (far:Tendsto (fun x=>‖y x‖) f atTop)
    (old:∀ᶠx in f,ActualOldUnscaledMaxwellAndErnstRowsAtThePhysicalMass
      gC TV ZV Er Φ β Λ (S x) (ef x) (X x) (y x) L μ)
    (v w:V→ℝ)(ν:V→V3)
    (vp:Tendsto (fun x=>(v x)^2-Λ (y x)) f (𝓝 0)) (wp:Tendsto (fun x=>(w x)^2) f (𝓝 0))
    (un:∀ᶠx in f,sq3 (ν x)=1):
    (∀ᶠx in f,(S x).t*((v x)^2+(w x)^2)≤(v x)^2-(w x)^2) ∧
    Tendsto (fun x=>testCurrent (S x) (ef x) (X x) (-(actualWeakErnstP Er (y x)).im) (v x) (w x)-
      (2:ℝ) • actualNativeFrameD gC Λ (y x)) f (𝓝 0) ∧
    Tendsto (fun x=>dot3 (ν x) (testCurrent (S x) (ef x) (X x) (-(actualWeakErnstP Er (y x)).im) (v x) (w x))-
      2*dot3 (ν x) (actualNativeFrameD gC Λ (y x))) f (𝓝 0) := by
  let x:=fun j=>μ⁻¹ • y j
  have xy (j:V):μ • x j=y j:=by simp only [x,smul_smul,mul_inv_cancel₀ μp.ne',one_smul]
  have scale:Tendsto (fun j=>‖x j‖) f atTop:=by
    refine tendsto_atTop.mpr (fun a=>?_ )
    filter_upwards [far.eventually_ge_atTop (a*μ)] with j hj
    simpa only [x,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr μp),inv_mul_eq_div,le_div_iff₀ μp] using hj
  let S':=fun j=>actualSpinTheOldPairInOriginalMassUnits μ (S j)
  let g:=fun z=>gC (μ • z)
  let ht:=fun z=>Λ (μ • z)
  let Er':=fun z=>Er (μ • z)
  let Φ':=fun z=>Φ (μ • z)
  have raw:∀ᶠj in f,ActualLocalRealCartesianMaxwellAndErnstRowsAt g (fun z=>μ • TV (μ • z)) (fun z=>μ • ZV (μ • z))
      Er' Φ' β ht (S' j) (μ • ef j) (X j) (x j) L:=by
    filter_upwards [old] with j hj
    exact actual_spin_each_Ernst_Maxwell_and_graph_registration_in_the_true_unchanged_H_has_the_correct_covariance_in_the_bare_local_mass_scaled_array gC TV ZV Er Φ β Λ (S j) (ef j) (X j) (x j) L μ μp (by rw [xy];exact hj)
  have vp':Tendsto (fun j=>(v j)^2-ht (x j)) f (𝓝 0):=by simpa only [ht,xy] using vp
  obtain ⟨split,lim⟩:=local_normalized_arrays_pay_test_current g _ _ Er' Φ' β ht S'
    (fun j=>μ • ef j) X x L Lp scale raw v w ν vp' wp un
  have egrad:∀ᶠj in f,actualNativeFrameD g ht (x j)=μ • actualNativeFrameD gC Λ (y j):=by
    filter_upwards [old] with j hj
    have dg:DifferentiableAt ℝ Λ (μ • x j):=by rw [xy];exact hj.ljet
    simpa only [g,ht,xy] using actual_spin_the_true_old_cartesian_native_gradient_after_mass_dilation_is_the_correct_multiple_in_the_same_physical_triad gC Λ μ (x j) dg
  have Eqt (j:V):actualWeakErnstP Er' (x j)=actualWeakErnstP Er (y j):=by simp only [actualWeakErnstP,actualWeakErnstU,Er',xy]
  have unscaled:Tendsto (fun j=>testCurrent (S j) (ef j) (X j) (-(actualWeakErnstP Er (y j)).im) (v j) (w j)-
      (2:ℝ) • actualNativeFrameD gC Λ (y j)) f (𝓝 0) := by
    have H:=lim.const_smul μ⁻¹
    rw [smul_zero] at H
    apply H.congr'
    filter_upwards [egrad] with j d
    dsimp only [S']
    rw [Eqt,d,original_current_under_mass_units,smul_comm (2:ℝ) μ,←smul_sub,smul_smul,inv_mul_cancel₀ μp.ne',one_smul]
  have norm:∀ᶠj in f,sq3 (ν j)≤(1:ℝ)^2:=un.mono (fun j h=>by rw [h];norm_num)
  have contract:=actual_spin_any_bounded_true_normal_covector_contracts_a_vanishing_unscaled_native_vector_to_zero ν _ 1 zero_le_one norm unscaled
  refine ⟨split,unscaled,contract.congr (fun j=>?_)⟩
  simp [dot3,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  ring

#print axioms original_positive_mass_ADM_end_gives_the_two_scalar_flux_limits_without_unit_mass
end
end EMClassification.Tod3.C30RSeatFlux
