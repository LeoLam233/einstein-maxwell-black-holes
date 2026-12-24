import TOD2_C30R_ACTUAL_THE_TRUE_COMPLEX_SECOND_MAXWELL_LAW_AND_ORIGINAL_KILLING_SHIFT_FORCE_THE_SAME_LOG_TO_BE_HARMONIC_AND_THE_SAME_CARTAN_DIRECTIONAL_SCALAR_TO_HAVE_ZERO_DERIVATIVE_BEFORE_ANY_ROUNDNESS_M201
import TOD2_C30R_ACTUAL_THE_SAME_ORIGINAL_PRIMITIVE_AND_PHYSICAL_MAXWELL_FIELDS_PAY_THE_TRUE_EINSTEIN_EQUATION_AND_THE_FULL_SHIFT_ROTATION_ON_EVERY_SPACELIKE_CELL_WITHOUT_AN_OFF_CENTER_DIRAC_FRAME_M215
import TOD2_FORWARD_KN_ACTUAL_THE_NONEXTREME_ZERO_ROTATION_BRANCH_OF_THE_SAME_RAW_EINST_MAXWELL_GAUSS_WINDOW_AND_THE_SAME_IMPROVED_SPINOR_FORCES_PARALLEL_ELECTRIC_FIELD_M57

import TOD2_C30R_ACTUAL_ANY_ORIGINAL_FLAT_DEVELOPING_MAP_WITH_THE_TRUE_GRAM_PAYS_THE_KILLING_ROTATION_NORM_AND_FULL_CURVATURE_IN_EACH_NATIVE_CHART_WITHOUT_TRANSPORTING_OR_RESELECTING_A_SPINOR_M232

/-! The local improved spinor may belong to another chart. Its same Euclidean development reads the conformal Gram in the electrovac chart as well. Both alternatives for the rotation constant therefore determine the full original Hessian in the chart carrying the Einstein and Maxwell equations. -/
namespace EMClassification.Tod3.Recovery
open Set Filter Function Tod4 RestHarmonic SpinClifford SpinEnd StationaryRicci StationaryTransform ChartCovariance PairedGeometry StationaryRotation StationaryPrimitive SwitchedFlux KNConverse EMClassification.PairedFlux
open scoped Topology Matrix ContDiff BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 14500000
local notation "E" => SpaceTimeModel

private theorem kn_actual_the_common_spatial_development_on_the_true_original_chart_pays_its_full_conformal_curvature_and_controls_the_measured_electric_norm_from_the_genuine_shift_curl
    (Ω : Set SpaceModel) (O : IsOpen Ω) (h : SpatialCov2) (u b : SpaceModel→ℝ)
    (q : SpaceModel→Tangent) (Y : SpaceModel→SpaceModel)
    (H : ∀ a c,ContDiffOn ℝ ∞ (fun y=>h y a c) Ω) (U : ContDiffOn ℝ ∞ u Ω)
    (S : ∀ y∈Ω,∀ a c,h y a c=h y c a)
    (P : ∀ y∈Ω,∀ v : Tangent,v≠0→0<spinPhysicalQuadratic (h y) v)
    (qs : ∀ a,ContDiffOn ℝ ∞ (fun y=>q y a) Ω)
    (Ys : ContDiffOn ℝ ∞ Y Ω)
    (gram : ∀z∈Ω,(actualNativeSpatialJacobian Y z).transpose*actualNativeSpatialJacobian Y z=actualRecoveryMetric h u z)
    (K : ∀ y∈Ω,actualRecoveryCovectorJet h q y+(actualRecoveryCovectorJet h q y).transpose=0)
    (Tang : ∀ y∈Ω,∑ k : Ix3,actualRecoveryGradient h u y k*q y k=0)
    (field : ∀ y∈Ω,let J := actualSpinFrame (h y)
      let electricRow := J.transpose.mulVec (actualRecoveryLogDifferentialAxis u y)
      J.transpose*actualRecoveryRotationHalfExterior q y*J=
        b y • (horizontalCurvatureMatrix electricRow : SpinRealMatrix))
    (C₀ : ℝ)
    (C : ∀ y∈Ω,(b y)^2+sq3 ((actualSpinFrame (h y)).transpose.mulVec (q y))=C₀)
    (x : SpaceModel) (hx : x∈Ω) :
    (∀i j,actualNativeOriginalRiemannMatrix (actualRecoveryMetric h u) i j x=0) ∧
    (C₀≠0 → ∃w:ℝ,actualRecoveryElectricNormSquared h u=ᶠ[𝓝 x](fun _=>w)) := by
  let g := actualRecoveryMetric h u
  let Q := actualRecoveryConformalCovector u q
  have gs (i j : Ix3) : ContDiffOn ℝ ∞ (fun y=>g y i j) Ω := by
    change ContDiffOn ℝ ∞ (fun y=>(Real.exp (u y))^2*h y i j) Ω
    exact ((Real.contDiff_exp.comp_contDiffOn U).pow 2).mul (H i j)
  have gg (y : SpaceModel) (hy : y∈Ω) (i j : Ix3) : g y i j=g y j i := by
    change (Real.exp (u y))^2*h y i j=(Real.exp (u y))^2*h y j i
    rw [S y hy i j]
  have gp (y : SpaceModel) (hy : y∈Ω) : ∀ v : Tangent,v≠0→0<spinPhysicalQuadratic (g y) v :=
    actual_native_spin_conformal_metric_positive (h y) (Real.exp (u y)) (Real.exp_pos _) (P y hy)
  have qS (i : Ix3) : ContDiffOn ℝ ∞ (fun y=>Q y i) Ω := by
    change ContDiffOn ℝ ∞ (fun y=>Real.exp (2*u y)*q y i) Ω
    exact (Real.contDiff_exp.comp_contDiffOn ((contDiffOn_const : ContDiffOn ℝ ∞ (fun _ : SpaceModel=>(2:ℝ)) Ω).mul U)).mul (qs i)
  have ud (y : SpaceModel) (hy : y∈Ω) : DifferentiableAt ℝ u y :=
    (U.contDiffAt (O.mem_nhds hy)).differentiableAt (by simp)
  have qd (y : SpaceModel) (hy : y∈Ω) (a : Ix3) : DifferentiableAt ℝ (fun w=>q w a) y :=
    ((qs a).contDiffAt (O.mem_nhds hy)).differentiableAt (by simp)
  have Qk (y : SpaceModel) (hy : y∈Ω) :
      actualRecoveryCovectorJet g Q y+(actualRecoveryCovectorJet g Q y).transpose=0 :=
    actual_recovery_conformal_shift_covector_keeps_same_Killing_condition h u q y
      (ud y hy) (qd y hy)
      (fun a b=>((H a b).contDiffAt (O.mem_nhds hy)).differentiableAt (by simp))
      (S y hy) (P y hy) (K y hy) (Tang y hy)
  obtain ⟨flat,r,R⟩:=kn_actual_any_genuine_smooth_Euclidean_development_of_the_same_native_metric_supplies_its_full_flat_curvature_and_the_locally_constant_norm_of_the_rotation_of_each_actual_Killing_covector_in_the_given_chart Ω O g Y Q gs gg gp Ys gram qS Qk x hx
  refine ⟨flat,?_⟩
  intro C₀0
  refine ⟨r/C₀,?_⟩
  filter_upwards [R,O.eventually_mem hx] with y hy hyΩ
  have tr : dot3 ((actualSpinFrame (h y)).transpose.mulVec (actualRecoveryLogDifferentialAxis u y))
      ((actualSpinFrame (h y)).transpose.mulVec (q y))=0 :=
    (actual_recovery_same_g_inverse_pair_reads_true_frame (h y)
      (actualRecoveryLogDifferentialAxis u y) (q y) (S y hyΩ) (P y hyΩ)).trans (Tang y hyΩ)
  have energyIdentity := actual_recovery_conformal_rotation_norm_is_same_electric_length h u q y
    (b y) C₀ (ud y hyΩ) (qd y hyΩ) (S y hyΩ) (P y hyΩ) (field y hyΩ) (C y hyΩ) tr
  change actualRecoveryTwoFormNormSquared (g y) (actualRecoveryRotationHalfExterior Q y)=r at hy
  change actualRecoveryElectricNormSquared h u y=r/C₀
  apply (eq_div_iff C₀0).2
  rw [mul_comm,←energyIdentity]
  exact hy

theorem kn_actual_the_true_non_MP_Einstein_Maxwell_equations_in_any_given_original_electrovac_cell_and_the_same_Euclidean_development_of_its_conformal_metric_force_its_logarithmic_Hessian_without_moving_a_spinor_to_this_chart
    (Ω:Set E) (g:Cov2) (Er Φ:E→ℂ) (F K:E→Two) (P:ActualOriginalRotationChart Ω g Er Φ F K)
    (safe:∀z∈Ω,0<1+g z 0 0) (t β d:ℝ):
    let U:=originalU Er
    let W:=fun _:ℝ=>actualRecoveryNativeGaugeFromOldMetric g (registeredAngleD U (Real.pi/2))
    let G:=registeredAngleMetric g U W (Real.pi/2)
    let A:=registeredAngleFirst U Φ F K W (Real.pi/2)
    let B:=registeredAngleSecond U K W (Real.pi/2)
    let v:=restTimeWrittenSlice t
    let V:=knActualOriginalReducedSecondPotential Er
    let p:=fun z:E=> -(V z).re
    let _b:=fun z:SpaceModel=>(V (v z)).im
    let O:=v ⁻¹' Ω
    let h:=fun z=>restMassPhysicalSpatialBlock G (v z)
    let N:=fun z=>restMassTrueGraphLapse G (v z)
    let u:=fun z:SpaceModel=>Real.log (p (v z)+N z)
    let ξ:=fun (z:SpaceModel)(i:Ix3)=>G (v z) 0 i.succ
    let X:=fun z:SpaceModel=>(actualRecoveryTrueProductShift G (v z)).ofLp
    let c:=1-β^2-d^2
    (∀z∈O,∀w:Tangent,w≠0→0<spinPhysicalQuadratic (h z) w) →
    (∀z∈O,0<p (v z)+N z) →
    (∀z∈O,Complex.normSq (Φ (v z)/U (v z))=β^2 ∧ (p (v z))^2-(N z)^2=d^2) →
    (c≠0 ∨ 0<d) →
    (∀z∈O,actualRecoveryCovectorJet h ξ z+(actualRecoveryCovectorJet h ξ z).transpose=0) →
    (c≠0→∀z∈O,actualRecoveryAxialElectricRead u X z=0) →
    (∀z∈O,A (v z)=0) → (∀z∈O,∀i j:Ix3,readRealTwo B (v z) i.succ j.succ=0) →
    (∀i,ContDiffOn ℝ ∞ (fun y=>W 0 y i) Ω) →
    (∀z∈Ω,dOne (dChartOne (fun y=>realToComplexSlot (W 0 y)) z)=registeredPrimitiveTheta U K 0 z) →
    ∀Y:SpaceModel→SpaceModel,ContDiffOn ℝ ∞ Y O →
      (∀z∈O,(actualNativeSpatialJacobian Y z).transpose*actualNativeSpatialJacobian Y z=actualRecoveryMetric h u z) →
      ∀x∈O,actualRecoveryCovariantHessian h u x=0:=by
  intro U W G A B v V p b O h N u ξ X c pos plus parms nonMP kill axial first spatial ws wc Y Ys gram x ox
  obtain ⟨op,ns,us,_,hs,ξs,sy,_⟩:=kn_actual_the_same_original_stationary_section_produces_smooth_h_u_b_lapse_mixed_momentum_and_raises_it_to_the_actual_shift Ω g Er Φ F K P safe t pos plus
  have wt(z:E)(_hz:z∈Ω):W 0 z 0=1-registeredAngleD U (Real.pi/2) z:=rfl
  have gap(z:SpaceModel)(hz:z∈O):0<p (v z)+N z ∧ (p (v z))^2-(N z)^2=d^2:=⟨plus z hz,(parms z hz).2⟩
  have harm(z:SpaceModel)(hz:z∈O):actualRecoveryDensityLaplace h u z=0:=
    (kn_actual_the_closed_second_Maxwell_field_and_the_original_Killing_shift_on_the_true_primitive_force_harmonicity_and_zero_Cartan_drift_differential_before_any_parallelism_or_round_development Ω g Er Φ F K P safe t d z pos gap spatial hz ws wt wc (kill z hz)).1
  have law(z:SpaceModel)(hz:z∈O):=kn_actual_the_genuine_Killing_exterior_of_the_original_chart_reads_the_same_electric_rotation_twoform_of_the_original_shift_on_the_full_spacelike_slice_without_changing_the_Dirac_frame Ω g Er Φ F K P safe t d z hz pos gap (spatial z hz) (first z hz) ws wc
  have price(z:SpaceModel)(hz:z∈O):=kn_actual_the_original_scalar_constants_fix_the_same_triad_rotation_length_and_in_the_zero_case_annihilate_the_genuine_spatial_shift_and_imaginary_potential Ω g Er Φ F K P safe (v z) hz β d (pos z hz) (parms z hz).1 (parms z hz).2
  obtain ⟨gs,lor,conn⟩:=actual_recovery_the_true_prescribed_native_gauge_has_its_entire_Levi_Civita_connection_from_the_original_physical_chart Ω g Er Φ F K P safe
  have sym(z:E):(G z).transpose=G z:=actual_registered_metric_symmetry g U W P.gSymm (Real.pi/2) z
  have eT(z:SpaceModel)(hz:z∈O):∑k:Ix3,actualRecoveryGradient h u z k*ξ z k=0:=by
    have lo:ξ z=h z *ᵥ X z:=funext fun i=>actual_recovery_the_true_mixed_metric_row_is_the_covariant_spatial_shift_at_every_node G (v z) (conn _ hz) (lor _ hz) (sym _) (pos z hz) i
    rw [lo]
    by_cases cz:c=0
    · have xz:X z=0:=congrArg (fun q:SpaceModel=>q.ofLp) (((price z hz).2.2 cz).2)
      simp [xz]
    · exact (actual_recovery_lowered_true_shift_raised_du_pair (h z) (actualRecoveryLogDifferentialAxis u z) (X z) (sy z hz) (pos z hz)).trans (axial cz z hz)
  obtain ⟨flat,constant⟩:=kn_actual_the_common_spatial_development_on_the_true_original_chart_pays_its_full_conformal_curvature_and_controls_the_measured_electric_norm_from_the_genuine_shift_curl O op h u b ξ Y hs us sy pos ξs Ys gram kill eT (fun z hz=>(law z hz).2) c (fun z hz=>(price z hz).1) x ox
  by_cases cz:c=0
  · have dd:0<d:=nonMP.resolve_left (not_not_intro cz)
    have pp:0<p (v x):=by
      by_contra! neg
      have npos:0<N x:=by linarith only [plus x ox,neg]
      have prod:=mul_pos (plus x ox) (sub_pos.mpr (neg.trans_lt npos))
      nlinarith only [prod,(parms x ox).2,sq_pos_of_pos dd]
    have np(z:SpaceModel)(hz:z∈O):0<N z:=by
      have det:0<(h z).det:=(rest_mass_actual_spacelike_written_block_has_adapted_frame G (v z) (conn _ hz) (lor _ hz) (sym _) (pos z hz)).1
      exact (rest_mass_true_graph_normal_really_future_and_unit G (v z) (conn _ hz) (lor _ hz) det).1
    obtain ⟨ps,grad⟩:=kn_actual_two_native_smooth_lapse_log_reads_and_the_same_constant_gap_recover_the_entire_coordinate_free_gradient_and_original_scalar_smoothness O op (p∘v) N d plus (fun z hz=>(parms z hz).2) ns us
    have un:U (v x)≠0:=actual_recovery_positive_original_q_zero_implies_nonvanishing_of_its_Ernst_denominator Ω g Er Φ F K P _ ox (safe _ ox)
    obtain ⟨_,_,_,_,skB⟩:=actual_recovery_prescribed_zero_angle_rotation_has_both_complex_duals Ω g Er Φ F K P (W 0) ws wt wc (v x) ox un
    have sk(i j:Ix4):readRealTwo B (v x) i j= -readRealTwo B (v x) j i:=by
      simpa only [readRealTwo,Complex.neg_re] using congrArg Complex.re (skB i j)
    obtain ⟨pd,_,phys⟩:=kn_actual_the_negative_real_and_signed_imaginary_gradients_of_the_reduced_source_potential_are_the_two_genuine_time_contractions Ω g Er Φ F K P (W 0) ws wt wc (v x) ox un
    have sl:HasFDerivAt v restSpatialToSpaceTime x:=rest_time_written_slice_hasFDerivAt t x
    have axes(i:Ix3):fderiv ℝ (p∘v) x (endUnitAxis i)=fderiv ℝ p (v x) (eAxis i.succ):=by
      rw [(pd.hasFDerivAt.comp x sl).fderiv]
      change fderiv ℝ p (v x) (restSpatialToSpaceTime (endUnitAxis i))=_
      rw [rest_spatial_to_true_axes]
    have row(i:Ix3):readRealTwo B (v x) 0 i.succ= -(N x)*fderiv ℝ u x (endUnitAxis i):=by
      rw [(phys i.succ).1,←axes,(grad x ox (endUnitAxis i)).1]
      change -(N x*fderiv ℝ u x (endUnitAxis i))= -(N x)*fderiv ℝ u x (endUnitAxis i)
      exact (neg_mul (N x) _).symm
    have rb:readRealTwo B (v x)=actualRecoveryStaticElectricSlots (-(N x)) (actualRecoveryLogDifferentialAxis u x):=by
      ext i j
      refine Fin.cases (Fin.cases ?_ (fun k=>?_) j) (fun l=>Fin.cases ?_ (fun k=>?_) j) i
      · change readRealTwo B (v x) 0 0=0
        linarith only [sk 0 0]
      · exact row k
      · rw [sk,row];rfl
      · exact spatial x ox l k
    let O₄:=Ω∩(v∘actualRecoveryProductSpace)⁻¹' Ω
    have sv:Continuous v:=continuous_iff_continuousAt.mpr fun z=>(rest_time_written_slice_hasFDerivAt t z).continuousAt
    have vo:IsOpen O₄:=P.ernst.isOpen.inter (P.ernst.isOpen.preimage (sv.comp actualRecoveryProductSpace.continuous))
    have stem (z:SpaceModel) (hz:z∈O):G (v z)=actualRecoveryStaticBlock (N z^2) (h z):=by
      have zero:(actualRecoveryTrueProductShift G (v z)).ofLp=0:=congrArg (fun q:SpaceModel=>q.ofLp) (((price z hz).2.2 cz).2)
      have sh:=kn_actual_the_entire_genuine_original_ADM_metric_is_the_unit_determinant_shear_of_its_actual_normal_lapse_and_spatial_metric G (v z) (conn _ hz) (lor _ hz) (sym _) (pos z hz)
      have one:knActualUnitDetADMShear (X z)=1:=by
        change knActualUnitDetADMShear (actualRecoveryTrueProductShift G (v z)).ofLp=1
        rw [zero]
        ext i j
        refine Fin.cases ?_ (fun a=>?_) i <;> refine Fin.cases ?_ (fun c=>?_) j <;>
          simp [knActualUnitDetADMShear,Matrix.one_apply,Ne.symm (Fin.succ_ne_zero _)]
      change G (v z)=(knActualUnitDetADMShear (X z)).transpose*actualRecoveryStaticBlock (N z^2) (h z)*(knActualUnitDetADMShear (X z)) at sh
      simpa only [one,Matrix.transpose_one,one_mul,mul_one] using sh
    have metric:EqOn G (actualRecoveryStaticWritten (fun z=>N z^2) h) O₄:=by
      intro y hy
      let q:=actualRecoveryProductSpace y
      have f:v q+(y 0-t) • eAxis 0=y:=kn_actual_every_spacetime_point_is_a_true_time_translate_of_its_projected_original_section t y
      have ht:v q+(y 0-t) • eAxis 0∈Ω:=by rw [f];exact hy.1
      have eq:=kn_actual_the_registered_genuine_native_metric_itself_is_stationary_through_whole_original_Killing_translates Ω g Er Φ F K P (y 0-t) (v q) hy.2 ht
      change G (v q+(y 0-t) • eAxis 0)=G (v q) at eq
      rw [f] at eq
      exact eq.trans (stem q hy.2)
    have projection:actualRecoveryProductSpace (v x)=x:=by
      apply PiLp.ext;intro i;exact (rest_time_written_slice_reads t x i).2
    have vx:v x∈O₄:=⟨ox,by change v (actualRecoveryProductSpace (v x))∈Ω;rw [projection];exact ox⟩
    exact kn_actual_the_static_nonextreme_Einstein_equation_on_an_actual_open_native_four_dimensional_room_forces_the_electric_Hessian_to_vanish_in_arbitrary_coordinates O op h (p∘v) N u hs ps ns us sy pos np x ox d dd pp (parms x ox).2 flat harm grad G (readRealTwo B) t O₄ vo vx (fun i j=>(gs i j).mono Set.inter_subset_left) sym (fun _ hy=>lor _ hy.1) metric rb (law x ox).1
  · obtain ⟨r,eq⟩:=constant cz
    exact actual_recovery_original_chart_parallel_electric_from_same_local_constant_length O op h u hs us sy pos x ox flat harm r eq

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_the_true_non_MP_Einstein_Maxwell_equations_in_any_given_original_electrovac_cell_and_the_same_Euclidean_development_of_its_conformal_metric_force_its_logarithmic_Hessian_without_moving_a_spinor_to_this_chart
