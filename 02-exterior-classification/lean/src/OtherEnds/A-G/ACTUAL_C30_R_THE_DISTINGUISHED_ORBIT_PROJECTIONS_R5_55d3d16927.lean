import TOD6_OTHER_END_ACTUAL_C30R_THE_DISTINGUISHED_SMOOTH_SECTION_SUBSPACE_ITSELF_HAS_AN_INTRINSIC_SMOOTH_THREE_MANIFOLD_ATLAS_WITH_THE_TRUE_PHYSICAL_INCLUSION_IMMERSED_AND_THE_ORIGINAL_STATIONARY_PROJECTION_SMOOTH_R4
import TOD6_OTHER_END_ACTUAL_C30R_THE_ACTUAL_POSITIVE_CAUSAL_CONORMAL_ANNIHILATES_THE_SAME_SMOOTH_SECTION_SUBSPACE_COLUMNS_AND_MAKES_THEIR_REAL_INDUCED_METRIC_STRICTLY_POSITIVE_WITHOUT_STATIONARY_TRANSVERSALITY_R3
import integration_tod3.RestActualPhysicalGraphNativeMetricAtlas
open Set Filter Function Metric
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 6500
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

open Tod4 Tod3.RestHarmonic Tod3.SpinClifford
/-- The metric and its positive volume are read on the very same subtype of the
original exterior.  A time-oriented crossing function is used only to prove
spacelikeness; neither a horizontal replacement for the section nor regularity
of its projection enters the construction. -/
theorem ClassificationInput.actualSection_its_own_cooriented_smooth_subspace_has_the_true_spatial_metric_and_volume_with_all_native_transition_laws
    (H : ClassificationInput (M:=M) (S:=S)) (G:Set H.outside)
    (all:∀p:G,ActualS1CoorientedInteriorPhysicalGerm H G p.val):
    ∃ A:∀p:G,ActualOriginalSectionPhysicalChartData G p,
      letI : ChartedSpace SpaceModel G:=ActualOriginalSectionPhysicalChartData.nativeManifoldAtlas A
      letI : ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
      IsManifold CutModel ∞ G ∧ ContMDiff CutModel STModel ∞ (fun p:G=>p.val.val)∧
      ContMDiff CutModel CutModel ∞ (fun p:G=>H.actualOrbitProjection p.val)∧
      ∃ B:ActualSpatialMetricAtlas G,(∀p,B.chart p=(A p).chart)∧
        (∀p,B.metric p=restMassActualNativeSpatialSectionPull ((fun v:G=>v.val.val)∘(B.chart p).symm) H.g)∧
        (∀p y,y∈(B.chart p).target→0<(B.metric p y).det)∧
        ∀p,ContMDiffOn CutModel NativeSpaceModel ∞ (B.chart p) (B.chart p).source ∧
          ContMDiffOn NativeSpaceModel CutModel ∞ (B.chart p).symm (B.chart p).target:=by
  classical
  obtain ⟨A,U⟩:=actualSection_the_intrinsic_subspace_is_a_real_smooth_three_manifold_and_its_physical_inclusion_and_stationary_projection_are_both_smooth (G:=G) (fun p=>(all p).1)
  refine ⟨A,?_⟩
  letI : ChartedSpace SpaceModel G:=ActualOriginalSectionPhysicalChartData.nativeManifoldAtlas A
  letI : ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
  letI : IsManifold CutModel ∞ G:=U.1
  let s:=fun p:G=>p.val.val
  let c:=fun p:G=>(A p).chart
  let j:=fun p:G=>s ∘ (c p).symm
  have fC (p:G):ContMDiffOn CutModel NativeSpaceModel ∞ (c p) (c p).source:=by
    change ContMDiffOn CutModel NativeSpaceModel ∞ (chartAt SpaceModel p) (chartAt SpaceModel p).source
    exact contMDiffOn_chart
  have iC (p:G):ContMDiffOn NativeSpaceModel CutModel ∞ (c p).symm (c p).target:=by
    change ContMDiffOn NativeSpaceModel CutModel ∞ (chartAt SpaceModel p).symm (chartAt SpaceModel p).target
    exact contMDiffOn_chart_symm
  have ts (p:G):ContMDiffOn NativeSpaceModel STModel ∞ (j p) (c p).target:=U.2.1.comp_contMDiffOn (iC p)
  have pos (p:G)(y:SpaceModel)(hy:y∈(c p).target):
      0<(restMassActualNativeSpatialSectionPull (j p) H.g y).det:=by
    have fy:=(A p).writeSmooth y hy
    let v: G:=(c p).symm y
    obtain ⟨O,d,oo,vo,dc,F,z⟩:=(all v).2
    have eq:(extChartAt STModel (A p).ambient) ∘ j p=ᶠ[𝓝 y](extChartAt STModel (A p).ambient) ∘ (A p).writer:=by
      filter_upwards [(c p).open_target.eventually_mem hy] with x hx
      exact congrArg (extChartAt STModel (A p).ambient) ((A p).writeSmooth x hx).1
    have inj:Injective (fderiv ℝ ((extChartAt STModel (A p).ambient)∘j p) y):=by
      rw [eq.fderiv_eq];exact fy.2.2.2.1
    have es:j p y∈(extChartAt STModel (A p).ambient).source:=by
      change ((A p).chart.symm y).val.val ∈ (extChartAt STModel (A p).ambient).source
      rw [fy.1]
      exact fy.2.1
    have P:=H.the_actual_positive_causal_coorientation_of_the_same_section_gives_its_true_spatial_writer_strict_positive_physical_gram_at_every_interior_point
      G (c p) y hy (j p) (A p).ambient d (Eventually.of_forall fun _=>rfl) es
      ((ts p y hy).contMDiffAt ((c p).open_target.mem_nhds hy)) inj
      ((dc.contMDiffAt (oo.mem_nhds vo)).mdifferentiableAt (by simp)) (F v.val.val vo) z
    exact rest_mass_actual_same_native_gram_det_positive (j p) H.g y (actualMetric_symmetry H.g H.lorentz _) P.2.2.2
  have tr (p q x:G)(hx:x∈(c p).source∩(c q).source):DifferentiableAt ℝ ((c q)∘(c p).symm) (c p x):=
    (rest_mass_actual_native_chart_transition_cinfty _ _ _ hx (iC p) (fC q)).differentiableAt (by simp)
  let B:ActualSpatialMetricAtlas G:={
    chart:=c
    memSource:=fun p=>(A p).center
    metric:=fun p=>restMassActualNativeSpatialSectionPull (j p) H.g
    metricPositive:=pos
    metricSmooth:=fun p i k=>rest_mass_actual_native_section_pull_smooth_of_actual_tensor (j p) H.g H.g_smooth (c p).target (c p).open_target (ts p) i k
    transitionDiff:=tr
    metricTransition:=fun p q x hx=>rest_mass_actual_native_section_metric_overlap_from_actual_maps s H.g (c p) (c q) x hx
      ((ts p).contMDiffAt ((c p).open_target.mem_nhds ((c p).map_source hx.1)))
      ((ts q).contMDiffAt ((c q).open_target.mem_nhds ((c q).map_source hx.2))) (tr p q x hx) }
  exact ⟨U.1,U.2.1,U.2.2,B,fun _=>rfl,fun _=>rfl,pos,fun p=>⟨fC p,iC p⟩⟩
end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualSection_its_own_cooriented_smooth_subspace_has_the_true_spatial_metric_and_volume_with_all_native_transition_laws
