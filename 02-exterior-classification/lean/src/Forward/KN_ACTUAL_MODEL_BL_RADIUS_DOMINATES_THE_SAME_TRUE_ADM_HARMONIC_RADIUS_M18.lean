import TOD2_FORWARD_KN_ACTUAL_POSITIVE_MASS_GIVES_A_GLOBAL_RECIPROCAL_RADIUS_LOWER_KILLING_GAP_M18
import TOD2_FORWARD_KN_ACTUAL_PUBLISHED_MATCH_GIVES_SAME_PHYSICAL_CHART_AND_CO_FINAL_BL_END_M16
import integration_tod3.RecoveryActualADMTimeScaleIsUniquePublishedStationaryNormalization

/-! A true linear comparison of the two radii, rather than just
properness of the outer end. The actual harmonic lapse is O(1/r) by
the original Einstein--Maxwell receipt; the KN stationary
positive-mass lower bound forces r_BL-M to grow at least linearly.
This replaces extra asymptotic alignment assumptions about an
arbitrary matched chart. -/
namespace EMClassification.KNParameters
open Set Filter Function Topology KNConverse ConverseGlue Tod3.RestHarmonic Tod3.RestNewton Tod3.Recovery
open scoped ContDiff Manifold Topology BigOperators
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
local notation "E" => SpaceTimeModel
variable {M S:Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold STModel ∞ M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S] [IsManifold CutModel ∞ S]

theorem kn_actual_same_original_raw_ADM_and_matched_BL_radius_have_a_uniform_positive_linear_lower_comparison
    (H:ClassificationInput (M:=M) (S:=S)) (p:KNParameters) (τ:ℝ)
    (D:RestActualOriginalPhysicalEndReceipt H τ) (α θ:ℝ) (normal:NormalizesAtEnd H α)
    (C:ActualKNForwardMatchedPair H p α θ) :
    ∃c>0,∃R:ℝ,∀y:SpaceModel,R<‖y‖→
      let x:=restMassActualRawSpatialInverseFromHarmonic D.a D.a0 D.m D.A.inverseChart τ y
      c*‖y‖≤(C.toFun (H.selectedEnd.ι x)).2.1-p.mass := by
  let L:=D.critical
  let j:RestPhysicalComponent:=.inl (0,0)
  let K:=1+L.initialPrice j
  have init:=L.initial j
  have k0:0<K:=add_pos_of_pos_of_nonneg one_pos init.2.1
  have A:=actual_recovery_published_positive_stationary_scale_is_original_harmonic_clock H τ D α normal
  let R:=max (max D.productRadius (2*L.radius)) (max 1 (4*K))
  refine ⟨p.mass/(4*K),div_pos p.mass_pos (by positivity),R,?_⟩
  intro y hy x
  have product:D.productRadius<‖y‖:=((le_max_left _ _).trans (le_max_left _ _)).trans_lt hy
  have half:2*L.radius<‖y‖:=((le_max_right _ _).trans (le_max_left _ _)).trans_lt hy
  have y1:1≤‖y‖:=((le_max_left _ _).trans (le_max_right _ _)).trans hy.le
  have four:4*K≤‖y‖:=((le_max_right _ _).trans (le_max_right _ _)).trans hy.le
  have yp:0<‖y‖:=zero_lt_one.trans_le y1
  have raw:H.R<‖x‖:=by
    change H.R<‖restMassActualRawSpatialInverseFromHarmonic _ _ _ _ _ _‖
    rw [rest_mass_actual_same_spatial_inverse_reads_original_label]
    exact (D.simultaneousCut y product).2.1
  let loc:=H.selectedEnd.ι x
  have out:loc∈H.outside:=by
    let z:H.FarLabel:=⟨x,raw⟩
    change H.selectedEnd.ι z.val∈H.outside
    rw [←H.actualTailCut_val z];exact (H.actualTailCut z).val.property
  obtain ⟨Z,T,G,_⟩:=C.read loc out
  let z:=KNchartPoint p Z
  let r:=z.2.1.val
  have r0:0<r:=p.mass_pos.trans ((le_add_of_nonneg_right (Real.sqrt_nonneg _):p.mass≤p.outerRadius).trans_lt z.2.1.property)
  let g:=D.A.toPhysicalChart.metric (restTimeWrittenSlice τ y) 0 0
  have source:g=H.g loc (α • H.T loc) (α • H.T loc):=by
    have a:=actual_recovery_true_harmonic_time_square_on_same_selected_raw_label H τ D y product
    change g=D.a⁻¹^2*H.g loc (H.T loc) (H.T loc) at a
    rw [A]
    simp only [map_smul,_root_.smul_apply,smul_eq_mul]
    rw [a];ring
  have native:H.g loc (α • H.T loc) (α • H.T loc)=p.metric z ((1:ℝ),0,0) ((1:ℝ),0,0):=by
    have b:=G (α • H.T loc) (α • H.T loc)
    rw [T] at b
    exact b
  have upper:|g+1|≤K/‖y‖:=by
    have price:=init.2.2.2.1 y y1
    rw [(rest_actual_filled_tail_same_zeroth_first L.radius L.radius_pos (D.A.toPhysicalChart.state τ j) y half).1,Real.rpow_neg_one] at price
    change |g-originalRestFlatMetric 0 0|≤L.initialPrice j*‖y‖⁻¹ at price
    rw [(rest_actual_flat_time0_and_mixed 0).1,sub_neg_eq_add] at price
    rw [div_eq_mul_inv]
    exact price.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (inv_nonneg.mpr yp.le))
  have lo:=p.kn_actual_positive_stationary_mass_is_a_uniform_reciprocal_BL_radial_lower_bound z
  change p.mass/(2*r)≤p.metric z ((1:ℝ),0,0) ((1:ℝ),0,0)+1 at lo
  rw [←native,←source] at lo
  have cmp: p.mass*‖y‖≤K*(2*r):=(div_le_div_iff₀ (by positivity) yp).mp (lo.trans ((le_abs_self _).trans upper))
  change p.mass/(4*K)*‖y‖≤r-p.mass
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  nlinarith only [cmp,mul_le_mul_of_nonneg_left four p.mass_pos.le]

end
end EMClassification.KNParameters
#print axioms EMClassification.KNParameters.kn_actual_same_original_raw_ADM_and_matched_BL_radius_have_a_uniform_positive_linear_lower_comparison
