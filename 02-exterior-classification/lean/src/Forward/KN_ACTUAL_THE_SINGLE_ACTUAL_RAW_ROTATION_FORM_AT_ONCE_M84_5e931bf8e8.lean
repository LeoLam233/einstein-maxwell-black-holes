import TOD2_FORWARD_KN_ACTUAL_THE_ORIGINAL_ADM_RADIUS_MAP_DIFFERENTIATES_ITS_OWN_ELECTRIC_COVECTOR_IN_EVERY_UNSCALED_CARTESIAN_DIRECTION_WITHOUT_ANY_COORDINATE_ANGLE_OR_MODEL_AT_INFINITY_M83
import TOD2_FORWARD_KN_ACTUAL_THE_SINGLE_TRUE_SHELL_CHART_AND_ANY_PHYSICAL_SECTION_CHART_AUTOMATICALLY_REGISTER_THE_SAME_OLD_METRIC_SHIFT_AND_INVERSE_EUCLIDEAN_GRAM_M77
namespace EMClassification.Tod3.Recovery
open Set Filter Function SpinClifford Tod4 PairedGeometry SpatialChartCovariance
open scoped Topology Matrix BigOperators ContDiff Manifold
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4900000
variable {B M:Type*} [TopologicalSpace B] [ChartedSpace SpaceModel B] [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]

theorem kn_actual_the_actual_development_and_true_native_section_generate_the_full_unscaled_round_metric_original_electric_read_and_mixed_rotational_germ_exactly_on_their_common_chart
    (e a:OpenPartialHomeomorph B SpaceModel) (full:e.source=univ)
    (ef:ContMDiffOn CutModel CutModel ∞ e e.source) (ei:ContMDiffOn CutModel CutModel ∞ e.symm e.target)
    (af:ContMDiffOn CutModel CutModel ∞ a a.source) (ai:ContMDiffOn CutModel CutModel ∞ a.symm a.target)
    (sect:B→M) (g:MetricField M) (T:(z:M)→TVec z) (u:B→ℝ) (h:SpatialCov2)
    (sd:∀p,MDifferentiableAt CutModel STModel sect p) (μ:ℝ) (mp:0<μ) (c:SpaceModel) (axis:Tangent):
    let V:=e.target∩(e.symm ⁻¹' a.source)
    let f:=a∘e.symm
    let Y:=e∘a.symm
    let P:=sect∘a.symm
    let Q:=sect∘e.symm
    let ua:=u∘a.symm
    let ξ:=knActualNativeMapOneform P (fun p=>g p (T p))
    let Z:=knActualDevelopedOriginalSpatialShift Q g T (u∘e.symm)
    (∀q,dist (e q) c=μ*Real.exp (u q)) → (∀z∈e.target,(Z z).ofLp=cross3 axis (z-c).ofLp) →
    (∀x∈a.target,DifferentiableAt ℝ ua x) →
    (∀x∈a.target,(actualNativeSpatialJacobian Y x).transpose*actualNativeSpatialJacobian Y x=actualRecoveryMetric h ua x) →
    ∀y∈V,let J:=actualChartJacobian f y
      J.transpose*h (f y)*J=(μ^2/dist y c^2) • (1:SpinRealMatrix) ∧
        J.transpose *ᵥ (actualRecoveryLogDifferentialAxis ua (f y))=(dist y c^2)⁻¹ • (y-c).ofLp ∧
        actualRecoveryCovectorPull f ξ=ᶠ[𝓝 y]knActualOriginalCartesianRotationLowered μ c axis:=by
  intro V f Y P Q ua ξ Z rad rot us gram y hy J
  obtain ⟨vo,ft,fs,reads⟩:=kn_actual_a_single_original_full_shell_chart_and_a_native_section_chart_generate_the_same_Euclidean_metric_and_stationary_mixed_field_on_their_entire_actual_overlap e a full ef ei af ai sect g T u (actualRecoveryMetric h ua) sd gram
  have fd(z:SpaceModel) (hz:z∈V):DifferentiableAt ℝ f z:=(fs.contDiffAt (vo.mem_nhds hz)).differentiableAt (by simp)
  have sr(z:SpaceModel) (hz:z∈V):dist z c=μ*Real.exp (ua (f z)):=by
    have real:=rad (e.symm z)
    rw [e.right_inv hz.1] at real
    change dist z c=μ*Real.exp (u (a.symm (a (e.symm z))))
    rw [a.left_inv hz.2]
    exact real
  have rr:=sr y hy
  have eq:= (reads y hy).1
  change J.transpose*(Real.exp (ua (f y))^2 • h (f y))*J=1 at eq
  rw [Matrix.mul_smul,Matrix.smul_mul] at eq
  have tmp:(μ^2/dist y c^2)*(Real.exp (ua (f y))^2)=1:=by rw [rr,mul_pow];field_simp [mp.ne',Real.exp_ne_zero _]
  have gg:J.transpose*h (f y)*J=(μ^2/dist y c^2) • (1:SpinRealMatrix):=by
    calc
      _=(1:ℝ) • (J.transpose*h (f y)*J):=by rw [one_smul]
      _=((μ^2/dist y c^2)*(Real.exp (ua (f y))^2)) • (J.transpose*h (f y)*J):=by rw [tmp]
      _=_:=by rw [←smul_smul,eq]
  have ee:=kn_actual_the_measured_developed_Logarithm_has_the_literal_radial_derivative_on_the_whole_unscaled_Euclidean_shell_from_the_actual_distance_identity_not_an_electric_coordinate_assumption (ua∘f) c y μ mp ((us _ (ft hy)).comp y (fd y hy)) ((vo.eventually_mem hy).mono sr)
  rw [actual_recovery_scalar_differential_through_same_chart f ua y (fd y hy) (us _ (ft hy))] at ee
  refine ⟨gg,ee,(vo.eventually_mem hy).mono ?_⟩
  intro z hz
  have ag:=ai.contMDiffAt (a.open_target.mem_nhds (ft hz))
  have diff:MDifferentiableAt CutModel STModel P (f z):=(sd _).comp (f z) (ag.mdifferentiableAt (by simp))
  have germ:Q=ᶠ[𝓝 z](P∘f):=(vo.eventually_mem hz).mono (fun w hw=>by
    change sect (e.symm w)=sect (a.symm (a (e.symm w)))
    rw [a.left_inv hw.2])
  have pull:=kn_actual_the_spacetime_mixed_form_computed_on_the_developed_original_graph_is_the_true_pullback_of_the_native_mixed_form_under_its_genuine_inverse_spatial_chart P Q (fun p=>g p (T p)) f z diff (fd z hz) germ
  have rr':dist z c=μ*Real.exp ((u∘e.symm) z):=by
    have d:=rad (e.symm z)
    rwa [e.right_inv hz.1] at d
  exact pull.symm.trans (kn_actual_the_same_developed_stationary_metric_covector_on_the_real_section_is_the_mass_normalized_rotation_form_in_every_cartesian_direction Q g T (u∘e.symm) c z axis μ mp rr' (rot z hz.1))

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_the_actual_development_and_true_native_section_generate_the_full_unscaled_round_metric_original_electric_read_and_mixed_rotational_germ_exactly_on_their_common_chart
