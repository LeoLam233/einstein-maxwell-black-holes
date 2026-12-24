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

theorem ClassificationInput.ActualHorizonGraphBox.the_original_metric_on_any_genuine_generator_foliation_of_this_very_null_sheet_has_zero_radical_derivative_for_every_transverse_quadratic_screen_reading
    {H:ClassificationInput (M:=M) (S:=S)} {p:M} {V:Set M} (D:H.ActualHorizonGraphBox p V) (rig:D.OriginalSmoothPhysicalHorizon)
    {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (j:E→SpaceTimeModel) (w:E) (zero:j 0=0) (jc:ContDiffAt ℝ (1+1) j 0)
    (face:let G:=nullFluxBoxMetric (coordTensor H.g p) (extChartAt STModel p p) D.L
      let f:=horizonActualGraphDefining D.b
      ∀ᶠ y in 𝓝 (0:E),f (j y)=0 ∧ fderiv ℝ j y w=chartGradient G f (j y)):
    let G:=nullFluxBoxMetric (coordTensor H.g p) (extChartAt STModel p p) D.L
    ∀ᶠ y in 𝓝 (0:E),∀v:E,fderiv ℝ (fun z:E=>immersionMetric G j z v v) y w=0:=by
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
  have normal:∀ᶠ y in 𝓝 (0:E),∀v:E,immersionMetric G j y w v=0:=by
    filter_upwards [geom,face,js,eventually_eventually_nhds.mpr eq] with y h hy jy loc
    intro v
    obtain ⟨_,xs,_,_,_,ann,_⟩:=h
    have us:ContDiffAt ℝ (1+1) u y:=P.contDiff.contDiffAt.comp y jy
    have loc':j=ᶠ[𝓝 y] X ∘ u:=loc
    have md:fderiv ℝ j y=(fderiv ℝ X (u y)).comp (fderiv ℝ u y):=loc'.fderiv_eq.trans
      (fderiv_comp y (xs.differentiableAt (by simp)) (us.differentiableAt (by decide)))
    have limb:fderiv ℝ j y v=fderiv ℝ X (u y) (fderiv ℝ u y v):=DFunLike.congr_fun md v
    change chartB G (j y) (fderiv ℝ j y w) (fderiv ℝ j y v)=0
    rw [hy.2,limb];exact ann _
  filter_upwards [geom,face,js,eventually_eventually_nhds.mpr eq,eventually_eventually_nhds.mpr normal] with y h hy jy loc nr
  intro v
  obtain ⟨_,xs,hg,det,sym,ann,tot⟩:=h
  have ys:ContDiffAt ℝ (1+1) u y:=P.contDiff.contDiffAt.comp y jy
  obtain ⟨a,ha⟩:=in_any_genuine_C2_reparametrization_of_an_original_totally_geodesic_graph_the_covariant_acceleration_of_every_transverse_line_remains_in_the_original_graph_tangent_space G X u j y v (xs.of_le (by simp)) ys loc tot
  apply the_true_radical_screen_metric_time_derivative_vanishes_from_the_actual_covariant_acceleration_pairing_without_assuming_a_surjective_old_graph_parameterization G j y w v hg det sym jy nr
  rw [hy.2,←ha];exact ann a
end
end EMClassification
#print axioms EMClassification.ClassificationInput.ActualHorizonGraphBox.the_original_metric_on_any_genuine_generator_foliation_of_this_very_null_sheet_has_zero_radical_derivative_for_every_transverse_quadratic_screen_reading
