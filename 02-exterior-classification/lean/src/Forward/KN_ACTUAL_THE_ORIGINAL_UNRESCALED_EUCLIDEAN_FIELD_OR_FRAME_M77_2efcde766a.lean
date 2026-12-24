import TOD2_FORWARD_KN_ACTUAL_THE_SINGLE_TRUE_SHELL_CHART_AND_ANY_PHYSICAL_SECTION_CHART_AUTOMATICALLY_REGISTER_THE_SAME_OLD_METRIC_SHIFT_AND_INVERSE_EUCLIDEAN_GRAM_M77
import TOD2_FORWARD_KN_ACTUAL_THE_ORIGINAL_MEASURED_COVARIANT_KILLING_JET_OF_THE_TRUE_SHIFT_GIVES_A_SMOOTH_EUCLIDEAN_KILLING_FIELD_IN_ITS_ACTUAL_CONE_DEVELOPMENT_M62
import TOD2_FORWARD_KN_ACTUAL_THE_REAL_DEVELOPED_ORIGINAL_SHIFT_SELECTS_A_SINGLE_PROPER_POLAR_FRAME_AND_CONSTANT_PHYSICAL_ANGULAR_SPEED_BEFORE_READING_ANY_MAGNETIC_HEIGHT_M62
namespace EMClassification.Tod3.Recovery
open Set Filter Function Metric Tod4 PairedGeometry SpatialChartCovariance SpinClifford
open scoped Topology ContDiff Manifold Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 6300000
variable {B M:Type*} [TopologicalSpace B] [ChartedSpace SpaceModel B] [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]

theorem kn_actual_the_same_original_mass_shell_development_and_native_covariant_shift_rows_select_one_global_physical_rotation_and_proper_spherical_frame_with_no_independent_Euclidean_vector_field
    (e:OpenPartialHomeomorph B SpaceModel) (a:B→OpenPartialHomeomorph B SpaceModel) (src:e.source=univ)
    (c:SpaceModel) (r₀ μ:ℝ) (r0:0≤r₀) (range:e.target=actualRecoveryRadialExterior c r₀) (base:B)
    (ef:ContMDiffOn CutModel CutModel ∞ e e.source) (ei:ContMDiffOn CutModel CutModel ∞ e.symm e.target)
    (af:∀q,ContMDiffOn CutModel CutModel ∞ (a q) (a q).source)
    (ai:∀q,ContMDiffOn CutModel CutModel ∞ (a q).symm (a q).target) (cover:∀q,q∈(a q).source)
    (sect:B→M) (G:MetricField M) (T:(x:M)→TVec x) (u:B→ℝ) (h:B→SpatialCov2) (X:B→SpaceModel→SpaceModel)
    (sd:∀q,MDifferentiableAt CutModel STModel sect q)
    (rad:∀q,dist (e q) c=μ*Real.exp (u q)):
    let ua:=fun q=>u∘(a q).symm
    let ga:=fun q=>actualRecoveryMetric (h q) (ua q)
    let Y:=fun q=>e∘(a q).symm
    let ξ:=fun q=>knActualNativeMapOneform (sect∘(a q).symm) (fun w=>G w (T w))
    let η:=fun q=>actualRecoveryConformalCovector (ua q) (ξ q)
    let Z:=knActualDevelopedOriginalSpatialShift (sect∘e.symm) G T (u∘e.symm)
    (∀q,∀x∈(a q).target,(actualNativeSpatialJacobian (Y q) x).transpose*actualNativeSpatialJacobian (Y q) x=ga q x) →
    (∀q i j,ContDiffOn ℝ ∞ (fun y=>ga q y i j) (a q).target) →
    (∀q,∀x∈(a q).target,(ga q x).transpose=ga q x) →
    (∀q i,ContDiffOn ℝ ∞ (fun y=>η q y i) (a q).target) →
    (∀q,∀x∈(a q).target,actualRecoveryCovectorJet (ga q) (η q) x+(actualRecoveryCovectorJet (ga q) (η q) x).transpose=0) →
    (∀q,∀x∈(a q).target,ξ q x=h q x *ᵥ (X q x).ofLp) →
    (∀q,∀x∈(a q).target,DifferentiableAt ℝ (ua q) x ∧ fderiv ℝ (ua q) x (X q x)=0) →
    ∃(v:V3) (speed:ℝ) (R:SpaceModel≃ₗᵢ[ℝ]SpaceModel),0≤speed ∧ speed^2=sq3 v ∧
      (actualSpatialTransferMatrix R.toContinuousLinearEquiv.toContinuousLinearMap).det=1 ∧
      (∀y∈e.target,(Z y).ofLp=cross3 v (y-c).ofLp) ∧
      ∀r θ φ:ℝ,r₀<r → Z (c+r • R (WithLp.toLp 2 (actualRoundAngularPoint θ φ)))=
        r • R (WithLp.toLp 2 ((-speed) • actualRoundAngularPhi θ φ)):=by
  intro ua ga Y ξ η Z gram gs sym smoothη kill low tang
  have each(y:SpaceModel) (hy:y∈e.target):
      ContDiffAt ℝ ∞ Z y ∧ inner ℝ (y-c) (Z y)=0 ∧
      ∀i j,actualRecoveryFlatKillingSlot Z y i j+actualRecoveryFlatKillingSlot Z y j i=0:=by
    let q:=e.symm y
    let V:=e.target∩(e.symm ⁻¹' (a q).source)
    let f:SpaceModel→SpaceModel:=(a q)∘e.symm
    have vy:y∈V:=⟨hy,cover q⟩
    obtain ⟨vo,fv,fs,read⟩:=kn_actual_a_single_original_full_shell_chart_and_a_native_section_chart_generate_the_same_Euclidean_metric_and_stationary_mixed_field_on_their_entire_actual_overlap e (a q) src ef ei (af q) (ai q) sect G T u (ga q) sd (gram q)
    have z:=kn_actual_a_genuine_developing_room_and_the_true_original_raised_shift_one_form_give_all_Euclidean_Killing_components_without_a_separate_Lie_derivative (a q).target V (a q).open_target vo (ga q) (η q) f Z fv fs (gs q) (sym q) (smoothη q) (kill q) (fun z hz=>(read z hz).1) (fun z hz=>(read z hz).2)
    have rr:∀ᶠ b in 𝓝 y,‖b-c‖=μ*Real.exp (ua q (f b)):=(vo.eventually_mem vy).mono (fun b hb=>by
      have bk:(a q).symm (f b)=e.symm b:=(a q).left_inv hb.2
      change ‖b-c‖=μ*Real.exp (u ((a q).symm (f b)))
      rw [bk,←rad, e.right_inv hb.1,dist_eq_norm])
    have vd:=(fs.contDiffAt (vo.mem_nhds vy)).differentiableAt (by simp)
    have ra:=kn_actual_raising_the_same_conformal_original_mixed_oneform_in_the_true_Euclidean_development_transports_the_unscaled_physical_vector_and_its_radial_orthogonality f y c μ (X q) Z (h q) (ξ q) (ua q) vd (tang q _ (fv vy)).1 (read y vy).1 (low q _ (fv vy)) (read y vy).2 rr (tang q _ (fv vy)).2
    exact ⟨z.1.contDiffAt (vo.mem_nhds vy),ra.2,z.2 y vy⟩
  have bo:base∈e.source:=by rw [src];exact mem_univ _
  have all:=kn_actual_the_one_flat_developed_physical_shift_selects_one_global_proper_polar_chart_and_its_signed_raw_angular_speed_without_an_angular_height_assumption c r₀ r0 (e base) (range ▸ e.map_source bo) Z
  rw [←range] at all
  exact all (fun y hy=>((each y hy).1.of_le (by simp)).contDiffWithinAt) (fun y hy=>(each y hy).2.1) (fun y hy=>(each y hy).2.2)

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_the_same_original_mass_shell_development_and_native_covariant_shift_rows_select_one_global_physical_rotation_and_proper_spherical_frame_with_no_independent_Euclidean_vector_field
