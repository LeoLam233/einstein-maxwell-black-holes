import TOD6_OTHER_END_ACTUAL_ON_THE_WHOLE_ACTUAL_SMOOTH_HORIZON_GRAPH_NEAR_A_VISIBLE_ORIGINAL_EVENT_EVERY_NATIVE_NULL_TANGENT_IS_A_MULTIPLE_OF_THE_TRUE_METRIC_GRADIENT_OF_ITS_OWN_DEFINING_HEIGHT
import TOD6_OTHER_END_ACTUAL_EVERY_ACTUAL_POINT_OF_THE_ORDINARY_NULL_HEIGHT_ZERO_GERM_OWNS_THE_ORIGINAL_SMOOTH_GRAPH_TANGENT_ACCELERATION_METRIC_JET_AND_RADICAL_ANNIHILATOR_USED_TO_DESCEND_THE_PHYSICAL_SCREEN_R2
import TOD6_OTHER_END_ACTUAL_A_GENUINE_C2_REPARAMETRIZATION_OF_A_TOTALLY_GEODESIC_ORIGINAL_GRAPH_RETAINS_COVARIANT_ACCELERATION_IN_THE_OLD_TANGENT_SPACE_WITHOUT_PRESUPPOSING_A_QUOTIENT_METRIC_R2
import TOD6_OTHER_END_ACTUAL_THE_ORIGINAL_SCREEN_KOSZUL_IDENTITY_REQUIRES_ONLY_ZERO_TRUE_RADICAL_PAIRING_WITH_THE_SAME_COVARIANT_TRANSVERSE_ACCELERATION_AND_NOT_A_SURJECTIVE_PARAMETER_FRAME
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

theorem ClassificationInput.ActualHorizonGraphBox.every_genuine_C2_parametrization_of_the_same_original_null_sheet_with_a_null_clock_column_has_that_column_in_its_actual_radical_at_every_nearby_point
    {H:ClassificationInput (M:=M) (S:=S)} {p:M} {V:Set M} (D:H.ActualHorizonGraphBox p V) (rig:D.OriginalSmoothPhysicalHorizon)
    {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (j:E→SpaceTimeModel) (w:E) (zero:j 0=0) (jc:ContDiffAt ℝ (1+1) j 0)
    (face:let G:=nullFluxBoxMetric (coordTensor H.g p) (extChartAt STModel p p) D.L
      let f:=horizonActualGraphDefining D.b
      ∀ᶠ y in 𝓝 (0:E),f (j y)=0 ∧ chartB G (j y) (fderiv ℝ j y w) (fderiv ℝ j y w)=0):
    let G:=nullFluxBoxMetric (coordTensor H.g p) (extChartAt STModel p p) D.L
    let f:=horizonActualGraphDefining D.b
    ∀ᶠ y in 𝓝 (0:E),∃a:ℝ, fderiv ℝ j y w=a • chartGradient G f (j y):=by
  let G:=nullFluxBoxMetric (coordTensor H.g p) (extChartAt STModel p p) D.L
  let f:=horizonActualGraphDefining D.b
  let X:=fun u:SpaceModel=>fluxBoxFrame 1 (by norm_num) (D.b u,u)
  let P:=nullAreaGraphProjection
  let u:=P ∘ j
  have jt:Tendsto j (𝓝 0) (𝓝 0):=zero ▸ jc.continuousAt.tendsto
  have localData:=jt.eventually (D.the_true_zero_height_germ_itself_owns_its_original_smooth_graph_its_totally_geodesic_tangent_accelerations_and_every_radical_annihilator_needed_for_screen_descent rig)
  have geom:∀ᶠ y in 𝓝 (0:E), X (u y)=j y ∧ ContDiffAt ℝ ∞ X (u y) ∧ MetricJetAt G (j y) ∧ (G (j y)).det≠0 ∧
    (∀a b,chartB G (j y) a b=chartB G (j y) b a) ∧
    (∀a:SpaceModel,chartB G (j y) (chartGradient G f (j y)) (fderiv ℝ X (u y) a)=0) ∧
    (∀a b:SpaceModel,∃d:SpaceModel,fderiv ℝ X (u y) d=immersionSecond G X (u y) a b):=by
    filter_upwards [localData,face] with y a hy;exact a hy.1
  have eq:j=ᶠ[𝓝 (0:E)] X ∘ u:=geom.mono fun _ h=>h.1.symm
  have js:∀ᶠ y in 𝓝 (0:E),ContDiffAt ℝ (1+1) j y:=jc.eventually (by decide)
  have uz:u 0=0:=by simp [u,Function.comp_def,zero]
  have ut:Tendsto u (𝓝 0) (𝓝 0):=uz ▸ (P.continuous.continuousAt.comp jc.continuousAt).tendsto
  have line:∀ᶠ y in 𝓝 (0:E),∀v:SpaceTimeModel,
      fderiv ℝ f (X (u y)) v=0 → chartB G (X (u y)) v v=0 →
        ∃ a:ℝ,v=a • chartGradient G f (X (u y)) :=
    ut.eventually (D.every_null_tangent_to_the_actual_original_graph_is_pointwise_a_multiple_of_its_native_metric_gradient_on_one_open_sheet_patch rig)
  filter_upwards [geom,face,js,eventually_eventually_nhds.mpr eq,line] with y h hy jy loc ln
  obtain ⟨hx,xs,_,det,sym,ann,_⟩:=h
  rw [hx] at ln
  apply ln _ _ hy.2
  have us:ContDiffAt ℝ (1+1) u y:=P.contDiff.contDiffAt.comp y jy
  have loc':j=ᶠ[𝓝 y] X ∘ u:=loc
  have md:fderiv ℝ j y=(fderiv ℝ X (u y)).comp (fderiv ℝ u y):=loc'.fderiv_eq.trans
    (fderiv_comp y (xs.differentiableAt (by simp)) (us.differentiableAt (by decide)))
  have limb:fderiv ℝ j y w=fderiv ℝ X (u y) (fderiv ℝ u y w):=DFunLike.congr_fun md w
  rw [←chartGradient_pair G f (j y) _ (isUnit_iff_ne_zero.mpr det),sym]
  rw [limb];exact ann _
end
end EMClassification
#print axioms EMClassification.ClassificationInput.ActualHorizonGraphBox.every_genuine_C2_parametrization_of_the_same_original_null_sheet_with_a_null_clock_column_has_that_column_in_its_actual_radical_at_every_nearby_point
