import TOD2_C30R_ACTUAL_ONE_GENUINE_EUCLIDEAN_DEVELOPMENT_AND_THE_ORIGINAL_EINSTEIN_MAXWELL_CELL_FORCE_THE_FULL_NON_MP_LOGARITHMIC_HESSIAN_WITHOUT_MOVING_A_SPINOR_OR_FRAME_TO_THIS_CHART_M242
import TOD2_FORWARD_KN_ACTUAL_ANY_WHOLE_DEVELOPED_OPEN_DOMAIN_BECOMES_AN_ORIGINAL_SMOOTH_CHART_FROM_ITS_OWN_LOCAL_FULL_RANK_JETS_M25
import TOD2_FORWARD_KN_ACTUAL_THE_ORIGINAL_UNRESCALED_SHELL_AND_ITS_TRUE_STATIONARY_SHIFT_FORCE_ONE_GLOBAL_PROPER_ROTATION_WITHOUT_ANY_INDEPENDENT_EUCLIDEAN_FIELD_OR_FRAME_M77
import TOD2_FORWARD_KN_ACTUAL_THE_SINGLE_ACTUAL_RAW_SHELL_MAP_AND_ONE_NATIVE_SECTION_CHART_REGISTER_ITS_COMPLETE_UNSCALED_METRIC_ELECTRIC_RADIAL_JET_AND_TRUE_MIXED_ROTATION_FORM_AT_ONCE_M84

/-! The intrinsically obtained homeomorphism onto the complete exterior is already smooth because its genuine conformal Gram is positive. In that very chart the original mixed metric, which is Killing and tangent to the true lapse levels, produces one global rotation. No smooth shell coordinates, ancillary Euclidean rotation or orthogonal polar frame are part of the input. -/
namespace EMClassification.Tod3.Recovery
open Set Filter Function Metric Tod4 PairedGeometry SpatialChartCovariance SpinClifford SpinEnd
open scoped Topology ContDiff Manifold Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 11000000
variable {B M:Type*} [TopologicalSpace B] [ChartedSpace SpaceModel B] [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]

theorem kn_actual_the_complete_developed_original_exterior_and_its_intrinsic_stationary_shift_determine_the_smooth_global_metric_rotation_and_all_three_unscaled_polar_germs_without_a_shell_chart_or_a_Killing_field_as_input
    (A:ActualSpatialMetricAtlas B) (base:B) (Y:B→SpaceModel) (c:SpaceModel) (μ r₀:ℝ) (mp:0<μ) (r0:0≤r₀)
    (u:B→ℝ) (sect:B→M) (G:MetricField M) (T:(w:M)→TVec w)
    (sd:∀q,MDifferentiableAt CutModel STModel sect q)
    (ac:∀q,ContMDiffOn CutModel CutModel ∞ (A.chart q) (A.chart q).source)
    (ai:∀q,ContMDiffOn CutModel CutModel ∞ (A.chart q).symm (A.chart q).target)
    (rad:∀q,dist (Y q) c=μ*Real.exp (u q))
    (F:B≃ₜactualRecoveryRadialExterior c r₀) (read:∀q,(F q).val=Y q):
    let a:=A.chart
    let ua:=fun q=>u∘(a q).symm
    let ξ:=fun q=>knActualNativeMapOneform (sect∘(a q).symm) (fun w=>G w (T w))
    (∀q,ContDiffOn ℝ ∞ (ua q) (a q).target) →
    (∀q y,y∈(a q).target → (A.metric q y).transpose=A.metric q y ∧
      ∀w:Tangent,w≠0→0<spinPhysicalQuadratic (A.metric q y) w) →
    (∀q y,y∈(a q).target→ContDiffAt ℝ ∞ (Y∘(a q).symm) y ∧
      (actualNativeSpatialJacobian (Y∘(a q).symm) y).transpose*actualNativeSpatialJacobian (Y∘(a q).symm) y=actualRecoveryMetric (A.metric q) (ua q) y) →
    (∀q y,y∈(a q).target→(∀i,ContDiffAt ℝ ∞ (fun z=>ξ q z i) y) ∧
      actualRecoveryCovectorJet (A.metric q) (ξ q) y+(actualRecoveryCovectorJet (A.metric q) (ξ q) y).transpose=0) →
    (∀q y,y∈(a q).target→actualRecoveryAxialElectricRead (ua q) (actualNativeRaiseCovector (A.metric q) (ξ q)) y=0) →
    ∃e:OpenPartialHomeomorph B SpaceModel,e.source=univ ∧ e.target=actualRecoveryRadialExterior c r₀ ∧ (∀x,e x=Y x) ∧
      ContMDiffOn CutModel CutModel ∞ e e.source ∧ ContMDiffOn CutModel CutModel ∞ e.symm e.target ∧
      ∃(v:V3) (speed:ℝ) (R:SpaceModel≃ₗᵢ[ℝ]SpaceModel),0≤speed ∧ speed^2=sq3 v ∧
        (actualSpatialTransferMatrix R.toContinuousLinearEquiv.toContinuousLinearMap).det=1 ∧
        (let Z:=knActualDevelopedOriginalSpatialShift (sect∘e.symm) G T (u∘e.symm)
         (∀y∈e.target,(Z y).ofLp=cross3 v (y-c).ofLp) ∧
         ∀r θ φ:ℝ,r₀<r→Z (c+r • R (WithLp.toLp 2 (actualRoundAngularPoint θ φ)))=
           r • R (WithLp.toLp 2 ((-speed) • actualRoundAngularPhi θ φ))) ∧
        ∀q y,y∈e.target∩(e.symm ⁻¹' (a q).source)→
          let f:SpaceModel→SpaceModel:=a q∘e.symm
          let j:=actualChartJacobian f y
          j.transpose*A.metric q (f y)*j=(μ^2/dist y c^2) • (1:SpinRealMatrix) ∧
          j.transpose *ᵥ (actualRecoveryLogDifferentialAxis (ua q) (f y))=(dist y c^2)⁻¹ • (y-c).ofLp ∧
          actualRecoveryCovectorPull f (ξ q)=ᶠ[𝓝 y]knActualOriginalCartesianRotationLowered μ c v:=by
  intro a ua ξ us price dev field tang
  let g:=fun q=>actualRecoveryMetric (A.metric q) (ua q)
  let η:=fun q=>actualRecoveryConformalCovector (ua q) (ξ q)
  let X:=fun q y=>WithLp.toLp 2 (actualNativeRaiseCovector (A.metric q) (ξ q) y)
  have sy(q y)(hy:y∈(a q).target)(i j:Ix3):A.metric q y i j=A.metric q y j i:=
    congrArg (fun m:SpinRealMatrix=>m j i) (price q y hy).1
  have symg(q y)(hy:y∈(a q).target):(g q y).transpose=g q y:=by
    ext i j
    change (Real.exp (ua q y))^2*A.metric q y j i=(Real.exp (ua q y))^2*A.metric q y i j
    rw [sy q y hy j i]
  have hp(q y)(hy:y∈(a q).target):∀w:Tangent,w≠0→0<spinPhysicalQuadratic (g q y) w:=
    actual_native_spin_conformal_metric_positive (A.metric q y) (Real.exp (ua q y)) (Real.exp_pos _) (price q y hy).2
  have rank(q y)(hy:y∈(a q).target):IsUnit (actualNativeSpatialJacobian (Y∘(a q).symm) y).det:=by
    let J:=actualNativeSpatialJacobian (Y∘(a q).symm) y
    have unit:IsUnit (g q y).det:=actual_native_spin_h_det_unit (g q y)
      (fun i j=>congrArg (fun m:SpinRealMatrix=>m j i) (symg q y hy)) (hp q y hy)
    change IsUnit J.det
    apply isUnit_iff_ne_zero.mpr
    intro bad
    apply (isUnit_iff_ne_zero.mp unit)
    have w:J.transpose*J=g q y:=(dev q y hy).2
    rw [←w,Matrix.det_mul,bad,mul_zero]
  let Ω:=actualRecoveryRadialExterior c r₀
  obtain ⟨e,full,target,ey,ef,ei⟩:=kn_actual_genuine_whole_open_development_gets_a_native_full_diffeomorphism_from_its_orbit_jets Ω (actual_recovery_radial_exterior_open c r₀) base Y F read (fun q=>by
    have own:q∈(a q).source:=A.memSource q
    have y:(a q) q∈(a q).target:=(a q).map_source own
    exact ⟨a q,own,(ac q).contMDiffAt ((a q).open_source.mem_nhds own),(ai q).contMDiffAt ((a q).open_target.mem_nhds y),(dev q _ y).1,rank q _ y⟩)
  have eY:(e:B→SpaceModel)=Y:=funext ey
  have gram(q z)(hz:z∈(a q).target):
      (actualNativeSpatialJacobian (e∘(a q).symm) z).transpose*actualNativeSpatialJacobian (e∘(a q).symm) z=g q z:=by
    rw [eY];exact (dev q z hz).2
  have gs(q:B)(i j:Ix3):ContDiffOn ℝ ∞ (fun y=>g q y i j) (a q).target:=by
    change ContDiffOn ℝ ∞ (fun y=>(Real.exp (ua q y))^2*A.metric q y i j) (a q).target
    exact ((Real.contDiff_exp.comp_contDiffOn (us q)).pow 2).mul (A.metricSmooth q i j)
  have es(q:B)(i:Ix3):ContDiffOn ℝ ∞ (fun y=>η q y i) (a q).target:=by
    change ContDiffOn ℝ ∞ (fun y=>Real.exp (2*ua q y)*ξ q y i) (a q).target
    exact (Real.contDiff_exp.comp_contDiffOn ((contDiffOn_const:ContDiffOn ℝ ∞ (fun _:SpaceModel=>(2:ℝ)) (a q).target).mul (us q))).mul
      (fun y hy=>((field q y hy).1 i).contDiffWithinAt)
  have ud(q y)(hy:y∈(a q).target):DifferentiableAt ℝ (ua q) y:=
    ((us q).contDiffAt ((a q).open_target.mem_nhds hy)).differentiableAt (by simp)
  have lo(q y)(hy:y∈(a q).target):ξ q y=A.metric q y *ᵥ (X q y).ofLp:=by
    change ξ q y=A.metric q y *ᵥ ((A.metric q y)⁻¹ *ᵥ ξ q y)
    rw [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ (actual_native_spin_h_det_unit _ (sy q y hy) (price q y hy).2),Matrix.one_mulVec]
  have law(q y)(hy:y∈(a q).target):∑k:Ix3,actualRecoveryGradient (A.metric q) (ua q) y k*ξ q y k=0:=by
    rw [lo q y hy]
    exact (actual_recovery_lowered_true_shift_raised_du_pair (A.metric q y) (actualRecoveryLogDifferentialAxis (ua q) y) (X q y).ofLp (sy q y hy) (price q y hy).2).trans (tang q y hy)
  have kt(q y)(hy:y∈(a q).target):actualRecoveryCovectorJet (g q) (η q) y+(actualRecoveryCovectorJet (g q) (η q) y).transpose=0:=
    actual_recovery_conformal_shift_covector_keeps_same_Killing_condition (A.metric q) (ua q) (ξ q) y (ud q y hy)
      (fun i=>((field q y hy).1 i).differentiableAt (by simp))
      (fun i j=>((A.metricSmooth q i j).contDiffAt ((a q).open_target.mem_nhds hy)).differentiableAt (by simp))
      (sy q y hy) (price q y hy).2 (field q y hy).2 (law q y hy)
  have radial(q:B):dist (e q) c=μ*Real.exp (u q):=(congrArg (fun y=>dist y c) (ey q)).trans (rad q)
  obtain ⟨v,speed,R,non,ve,proper,rotation,angles⟩:=kn_actual_the_same_original_mass_shell_development_and_native_covariant_shift_rows_select_one_global_physical_rotation_and_proper_spherical_frame_with_no_independent_Euclidean_vector_field
    e a full c r₀ μ r0 target base ef ei ac ai A.memSource sect G T u A.metric X sd radial gram gs symg es kt lo (fun q y hy=>⟨ud q y hy,(actual_spin_directional_from_true_cartesian_axes (ua q) y (X q y)).trans (tang q y hy)⟩)
  exact ⟨e,full,target,ey,ef,ei,v,speed,R,non,ve,proper,⟨rotation,angles⟩,fun q=>
    kn_actual_the_actual_development_and_true_native_section_generate_the_full_unscaled_round_metric_original_electric_read_and_mixed_rotational_germ_exactly_on_their_common_chart e (a q) full ef ei (ac q) (ai q) sect G T u (A.metric q) sd μ mp c v radial rotation (ud q) (gram q)⟩

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_the_complete_developed_original_exterior_and_its_intrinsic_stationary_shift_determine_the_smooth_global_metric_rotation_and_all_three_unscaled_polar_germs_without_a_shell_chart_or_a_Killing_field_as_input
