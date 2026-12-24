import TOD6_OTHER_END_ACTUAL_THE_ORIGINAL_VISIBLE_ORDINARY_SHEET_HAS_A_NATIVE_ALL_ORDERS_CHART_OF_ITS_OWN_TRUE_GENERATORS_AND_TWO_SCREEN_ROWS_FROM_BARE_H
import TOD6_OTHER_END_ACTUAL_THE_PHYSICAL_DEFINING_HEIGHT_AND_ITS_TRUE_RADICAL_ON_AN_ORIGINAL_ORDINARY_SHEET_HAVE_THE_FULL_SMOOTH_GERM_OF_THE_ORIGINAL_INPUT
import TOD6_OTHER_END_ACTUAL_THE_EXACT_TRUE_HEIGHT_CAN_REPLACE_THE_LAST_NATIVE_GENERATOR_LABEL_BY_AN_INVERSE_CHART_SMOOTH_TO_ALL_ORDERS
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

theorem ClassificationInput.the_native_original_ordinary_sheet_has_a_true_two_label_generator_chart_whose_full_zero_section_is_exactly_the_actual_horizon_at_full_original_smoothness
    (H:ClassificationInput (M:=M) (S:=S)) (p:M) (hp:p∈H.HplusClosed)
    (hvis:p∈chronoFuture H.g H.timeDirection H.saturatedEnd):
    ∃ V:Set M,IsOpen V ∧ p∈V ∧ ∃ D:H.ActualHorizonGraphBox p V,D.OriginalSmoothPhysicalHorizon ∧
      ∃ (k X Y:TVec p) (W:SpaceTimeModel→OriginalGeneratorTubeParameters) (U:OriginalGeneratorTubeParameters→SpaceTimeModel),
        let e:=extChartAt STModel p
        let f:=horizonActualGraphDefining D.b
        let G:=nullFluxBoxMetric (coordTensor H.g p) (e p) D.L
        let Z:=chartGradient G f
        let m:=fun v:TVec p=>D.L.symm (chartForward p p v)
        H.g p k k=0 ∧ k≠0 ∧ LightScreen (H.g p) k X Y ∧ H.g p k (H.T p)=0 ∧
        W 0=0 ∧ U 0=0 ∧ ContDiffAt ℝ ∞ W 0 ∧ ContDiffAt ℝ ∞ U 0 ∧
        (∀ᶠ y:SpaceTimeModel in 𝓝 0,U (W y)=y ∧ (W y).2.2=f y ∧
          ((e.symm (e p+D.L y)∈H.HplusClosed) ↔ (W y).2.2=0) ∧
          (f y=0 → fderiv ℝ W y (Z y)=(1,(0,0)))) ∧
        (∀ᶠ q:OriginalGeneratorTubeParameters in 𝓝 0,W (U q)=q ∧
          (e.symm (e p+D.L (U q))∈H.HplusClosed ↔ q.2.2=0)) ∧
        (∀v:TVec p,(fderiv ℝ W 0 (m v)).2.2=H.g p k v ∧
          (fderiv ℝ W 0 (m v)).2.1=(H.g p X v,H.g p Y v)):=by
  obtain ⟨V,op,mem,D,rig,k,X,Y,_,R,ne,kn,screen,st,_,_,r0,_,rc,_,trace,rows,J,rj,rad⟩:=
    H.the_original_visible_ordinary_sheet_owns_a_native_chart_straightening_its_own_metric_gradient_and_reading_its_two_true_screen_labels_without_an_input_orbit_or_mark_at_full_original_smoothness p hp hvis
  let f:=horizonActualGraphDefining D.b
  let G:=nullFluxBoxMetric (coordTensor H.g p) (extChartAt STModel p p) D.L
  let Z:=chartGradient G f
  let W:=fun y:SpaceTimeModel=>((R y).1,((R y).2.1,f y))
  let θ:OriginalGeneratorTubeParameters→L[ℝ]ℝ:=ContinuousLinearMap.fst ℝ _ _
  let π:OriginalGeneratorTubeParameters→L[ℝ](ℝ×ℝ):=(ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)
  obtain ⟨f0,fc,face⟩:=D.the_true_four_dimensional_height_is_a_regular_defining_function_for_the_physical_horizon_and_its_metric_gradient_is_tangent_along_the_full_germ_at_full_original_smoothness rig
  obtain ⟨U,u0,uc,dw,left,right,der⟩:=the_true_generator_labels_can_be_kept_while_the_last_coordinate_is_replaced_by_the_actual_defining_height_to_obtain_an_exact_native_horizon_chart_at_full_original_smoothness R f J r0 f0 rc fc rj rad
  have w0:W 0=0:=by change ((R 0).1,((R 0).2.1,f 0))=0;rw [r0,show f 0=0 from f0];rfl
  have wc:ContDiffAt ℝ ∞ W 0:=(θ.contDiff.contDiffAt.comp 0 rc).prodMk ((π.contDiff.contDiffAt.comp 0 rc).prodMk fc)
  have un:Tendsto U (𝓝 0) (𝓝 0):=u0 ▸ uc.continuousAt.tendsto
  refine ⟨V,op,mem,D,rig,k,X,Y,W,U,kn,ne,screen,st,w0,u0,wc,uc,?_,?_,?_⟩
  · filter_upwards [left,face,der,trace] with y inv hy dj tr
    refine ⟨inv,rfl,hy.1,?_⟩
    intro h
    rw [dj]
    have dR:fderiv ℝ R y (Z y)=(1,(0,0)):=tr.2
    rw [dR,hy.2 h]
  · filter_upwards [right,un.eventually face] with q hq hface
    exact ⟨hq.1,hface.1.trans (by change f (U q)=0 ↔ q.2.2=0;rw [hq.2])⟩
  · intro v
    rw [dw.fderiv]
    have j:=rows v
    rw [rj.fderiv] at j
    exact j
end
end EMClassification
#print axioms EMClassification.ClassificationInput.the_native_original_ordinary_sheet_has_a_true_two_label_generator_chart_whose_full_zero_section_is_exactly_the_actual_horizon_at_full_original_smoothness
