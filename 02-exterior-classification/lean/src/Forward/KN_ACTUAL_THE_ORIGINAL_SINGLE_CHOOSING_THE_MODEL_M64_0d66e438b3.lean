import TOD2_FORWARD_KN_ACTUAL_THE_POSITIVE_GRAPH_LAPSE_IS_ONE_INTRINSIC_SCALAR_OF_THE_ORIGINAL_FOUR_METRIC_AND_STATIONARY_GENERATOR_ON_THE_SAME_GLOBAL_SECTION_M64

namespace EMClassification.Tod3.Recovery
open Set Function Filter Tod4 RestHarmonic PairedGeometry SpinClifford SpatialChartCovariance StationaryRicci StationaryTransform ChartCovariance
open scoped Topology ContDiff Manifold Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5500000
variable {B M:Type*} [TopologicalSpace B] [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]

theorem kn_actual_one_original_spacetime_graph_and_its_stationary_curvature_calibrate_the_native_lapse_and_log_of_the_same_potential_on_every_adapted_chart
    (A:ActualSpatialMetricAtlas B) (σ:B→M) (G:MetricField M) (T:(x:M)→TVec x) (p:M→ℝ)
    (smooth:∀q z,z∈(A.chart q).target→MDifferentiableAt CutModel STModel (σ∘(A.chart q).symm) z)
    (o q:B) (oq:o∈(A.chart q).source) (κ:SpaceTimeModel→M) (t:ℝ) (g:Cov2):
    let S:=restTimeWrittenSlice t
    let z:=A.chart q o
    let y:=S z
    let D:=mfderiv STModel STModel κ y
    (σ∘(A.chart q).symm)=ᶠ[𝓝 z](κ∘S) →
    MDifferentiableAt STModel STModel κ y → T (κ y)=D (eAxis 0) →
    (∀i j,g y i j=G (κ y) (D (eAxis i)) (D (eAxis j))) →
    A.metric q z=knActualOriginalSectionIntrinsicMetric A σ G q z →
    MetricConnectionAt g y → (g y).det<0 → (g y).transpose=g y →
    (∀v:Tangent,v≠0→0<spinPhysicalQuadratic (A.metric q z) v) →
    knActualIntrinsicGraphLapse A σ G T o=restMassTrueGraphLapse g y ∧
      Real.log (p (σ o)+knActualIntrinsicGraphLapse A σ G T o)=Real.log (p (κ y)+restMassTrueGraphLapse g y):=by
  intro S z y D germ kc clk slots induced conn lor sym pos
  let ξ:=knActualOriginalSectionCovector A σ (fun x=>G x (T x))
  have cov:=kn_actual_pulling_one_original_spacetime_covector_to_the_same_true_section_produces_all_native_shift_component_transitions_without_a_registration_axiom A σ (fun x=>G x (T x)) smooth
  have common:=kn_actual_the_inverse_metric_quadratic_price_of_any_true_graph_covector_is_equal_in_all_original_chart_labels A ξ cov o q o (A.memSource o) oq
  have base:σ ((A.chart q).symm (A.chart q o))=κ y:=germ.self_of_nhds
  rw [(A.chart q).left_inv oq] at base
  obtain ⟨h,forms⟩:=kn_actual_a_single_genuine_adapted_original_spacetime_chart_and_the_real_clock_generator_pay_all_six_spatial_and_all_three_mixed_atlas_slots A σ G T q z κ t g germ kc clk slots
  have hm:A.metric q z=restMassPhysicalSpatialBlock g y:=induced.trans h
  have op:∀v:Tangent,v≠0→0<spinPhysicalQuadratic (restMassPhysicalSpatialBlock g y) v:=hm ▸ pos
  have c:=kn_actual_the_physical_spacelike_Gauss_block_fixes_the_intrinsic_lapse_from_its_actual_mixed_row_and_Killing_square g y conn lor sym op
  have tt:G (σ o) (T (σ o)) (T (σ o))=g y 0 0:=by rw [base,clk];exact (slots _ _).symm
  have lapse:knActualIntrinsicGraphLapse A σ G T o=restMassTrueGraphLapse g y:=by
    change Real.sqrt (Matrix.trace ((A.metric o (A.chart o o))⁻¹*actualRecoveryRankOneCovector (ξ o (A.chart o o)))-G (σ o) (T (σ o)) (T (σ o)))=_
    change Matrix.trace ((A.metric o (A.chart o o))⁻¹*actualRecoveryRankOneCovector (ξ o (A.chart o o)))=Matrix.trace ((A.metric q z)⁻¹*actualRecoveryRankOneCovector (ξ q z)) at common
    change ξ q z=fun i=>g y 0 i.succ at forms
    rw [common,hm,forms,tt]
    exact c
  exact ⟨lapse,by rw [base,lapse]⟩

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_one_original_spacetime_graph_and_its_stationary_curvature_calibrate_the_native_lapse_and_log_of_the_same_potential_on_every_adapted_chart
