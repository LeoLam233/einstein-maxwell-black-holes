import TOD6_OTHER_END_ACTUAL_THE_ACTUAL_NULL_RADICAL_ON_THE_ORIGINAL_SHEET_IS_THE_ENTIRE_COMMON_KERNEL_OF_THE_NATIVE_HEIGHT_AND_EACH_TRUE_NULL_TANGENT_IN_AN_OPEN_AMBIENT_NEIGHBORHOOD_R4
import TOD6_OTHER_END_ACTUAL_A_TRUE_TWO_COMPONENT_LABEL_READING_IS_CONSTANT_ON_EACH_CLOSED_ORIGINAL_PATH_SEGMENT_WHEN_BOTH_INTERIOR_FIRST_VARIATIONS_VANISH
import TOD6_OTHER_END_ACTUAL_THE_LOCAL_INVERSE_OF_THE_NATIVE_NULL_GENERATOR_FLOW_READS_ITS_TIME_RATE_AS_ONE_AND_BOTH_SCREEN_LABELS_AND_TRANSVERSE_LABEL_AS_CONSTANT_AT_EVERY_NEARBY_EVENT_R7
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

theorem ClassificationInput.ActualHorizonGraphBox.the_two_genuine_screen_readings_are_constant_on_every_actual_null_horizon_arc_in_one_common_native_box_without_pregeodesicity
    {H:ClassificationInput (M:=M) (S:=S)} {p:M} {V:Set M}
    (D:H.ActualHorizonGraphBox p V) (rig:D.OriginalSmoothPhysicalHorizon)
    (W:SpaceTimeModel→OriginalGeneratorTubeParameters) (ws:ContDiffAt ℝ (1+1) W 0)
    (speed:let e:=extChartAt STModel p
      let f:=horizonActualGraphDefining D.b
      let G:=nullFluxBoxMetric (coordTensor H.g p) (e p) D.L
      ∀ᶠ y:SpaceTimeModel in 𝓝 0,f y=0→fderiv ℝ W y (chartGradient G f y)=(1,(0,0))):
    let e:=extChartAt STModel p
    let G:=nullFluxBoxMetric (coordTensor H.g p) (e p) D.L
    ∃ r>0,∀(a b:ℝ),a≤b→∀(c dc:ℝ→SpaceTimeModel),
      ContinuousOn c (Icc a b) → MapsTo c (Icc a b) (ball 0 r) →
      (∀t∈Icc a b,e.symm (e p+D.L (c t))∈H.HplusClosed) →
      (∀t∈Ioo a b, HasDerivAt c (dc t) t ∧ chartB G (c t) (dc t) (dc t)=0) →
      (W (c b)).2.1=(W (c a)).2.1:=by
  let e:=extChartAt STModel p
  let f:=horizonActualGraphDefining D.b
  let G:=nullFluxBoxMetric (coordTensor H.g p) (e p) D.L
  let π:OriginalGeneratorTubeParameters→L[ℝ](ℝ×ℝ):=(ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)
  obtain ⟨_,fs,geom⟩:=D.the_true_four_dimensional_height_is_a_regular_defining_function_for_the_physical_horizon_and_its_metric_gradient_is_tangent_along_the_full_germ rig
  have rad:=D.every_null_tangent_to_the_true_height_zero_surface_is_pointwise_collinear_with_its_own_radical_in_an_ambient_open_germ rig
  have wn:∀ᶠ y:SpaceTimeModel in 𝓝 0,ContDiffAt ℝ (1+1) W y:=ws.eventually (by decide)
  have fn:∀ᶠ y:SpaceTimeModel in 𝓝 0,ContDiffAt ℝ (1+1) f y:=fs.eventually (by decide)
  let Good:=fun y:SpaceTimeModel=>DifferentiableAt ℝ W y ∧ DifferentiableAt ℝ f y ∧
    (e.symm (e p+D.L y)∈H.HplusClosed→f y=0) ∧
    (f y=0→fderiv ℝ W y (chartGradient G f y)=(1,(0,0))) ∧
    (f y=0→∀ v:SpaceTimeModel,fderiv ℝ f y v=0→chartB G y v v=0→∃u:ℝ,v=u • chartGradient G f y)
  have gd:∀ᶠ y:SpaceTimeModel in 𝓝 0,Good y:=by
    filter_upwards [wn,fn,geom,speed,rad] with y wy fy he hs hr
    exact ⟨wy.differentiableAt (by decide),fy.differentiableAt (by decide),he.1.mp,hs,hr⟩
  obtain ⟨r,hr,sub⟩:=Metric.nhds_basis_ball.mem_iff.mp gd
  refine ⟨r,hr,?_⟩
  intro a b ab c dc cc box face vel
  let F:=π ∘ W ∘ c
  have wc:ContinuousOn W (ball (0:SpaceTimeModel) r):=fun y hy=>(sub hy).1.continuousAt.continuousWithinAt
  have fc:ContinuousOn F (Icc a b):=π.continuous.comp_continuousOn (wc.comp cc box)
  apply an_original_continuous_two_component_reading_with_zero_differential_only_on_the_open_segment_is_constant_also_at_both_endpoints F a b ab fc
  intro t ht
  have tI:=Ioo_subset_Icc_self ht
  obtain ⟨wD,fD,read,jet,radial⟩:=sub (box tI)
  have n:=read (face t tI)
  obtain ⟨ct,nul⟩:=vel t ht
  have tangent:fderiv ℝ f (c t) (dc t)=0:=by
    have h1:HasDerivAt (f ∘ c) (fderiv ℝ f (c t) (dc t)) t:=fD.hasFDerivAt.comp_hasDerivAt t ct
    have same:(f ∘ c)=ᶠ[𝓝 t] (fun _:ℝ=>(0:ℝ)):=by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
      have si:=Ioo_subset_Icc_self hs
      exact (sub (box si)).2.2.1 (face s si)
    exact h1.unique ((hasDerivAt_const t (0:ℝ)).congr_of_eventuallyEq same)
  obtain ⟨u,eq⟩:=radial n _ tangent nul
  have d:HasDerivAt F (π (fderiv ℝ W (c t) (dc t))) t:=π.hasFDerivAt.comp_hasDerivAt t (wD.hasFDerivAt.comp_hasDerivAt t ct)
  have no:π (fderiv ℝ W (c t) (dc t))=0:=by
    rw [eq,map_smul,jet n,map_smul]
    change u • (0:ℝ×ℝ)=0
    exact smul_zero _
  exact no ▸ d
end
end EMClassification
#print axioms EMClassification.ClassificationInput.ActualHorizonGraphBox.the_two_genuine_screen_readings_are_constant_on_every_actual_null_horizon_arc_in_one_common_native_box_without_pregeodesicity
