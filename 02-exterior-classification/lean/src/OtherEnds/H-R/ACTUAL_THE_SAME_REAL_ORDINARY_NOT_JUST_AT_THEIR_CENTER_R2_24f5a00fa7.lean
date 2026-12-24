import TOD6_OTHER_END_ACTUAL_ONE_COMMON_OPEN_NEIGHBORHOOD_OF_FULL_SMOOTHNESS_FOR_A_GENUINE_COORDINATE_MAP_PASSES_TO_ITS_SAME_ACTUAL_INVERSE_ON_A_COMMON_OPEN_TARGET_NEIGHBORHOOD_R2
import TOD6_OTHER_END_ACTUAL_THE_ORDINARY_TRUE_HORIZON_FROM_BARE_H_HAS_ITS_EXACT_GENERATOR_FLOW_AND_ITS_INVERSE_OF_ALL_ORDERS_ON_TWO_FIXED_OPEN_NEIGHBORHOODS_R2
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

theorem ClassificationInput.the_native_original_ordinary_sheet_has_a_true_two_label_generator_chart_whose_full_zero_section_is_exactly_the_actual_horizon_at_full_original_smoothness_on_two_fixed_open_neighborhoods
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
        (∀ᶠ y:SpaceTimeModel in 𝓝 0,ContDiffAt ℝ ∞ W y) ∧ (∀ᶠ q:OriginalGeneratorTubeParameters in 𝓝 0,ContDiffAt ℝ ∞ U q) ∧
        (∀ᶠ y:SpaceTimeModel in 𝓝 0,U (W y)=y ∧ (W y).2.2=f y ∧
          ((e.symm (e p+D.L y)∈H.HplusClosed) ↔ (W y).2.2=0) ∧
          (f y=0 → fderiv ℝ W y (Z y)=(1,(0,0)))) ∧
        (∀ᶠ q:OriginalGeneratorTubeParameters in 𝓝 0,W (U q)=q ∧
          (e.symm (e p+D.L (U q))∈H.HplusClosed ↔ q.2.2=0)) ∧
        (∀v:TVec p,(fderiv ℝ W 0 (m v)).2.2=H.g p k v ∧
          (fderiv ℝ W 0 (m v)).2.1=(H.g p X v,H.g p Y v)):=by
  obtain ⟨V,op,mem,D,rig,k,X,Y,_,R,ne,kn,screen,st,_,_,r0,_,rc,_,rcN,_,trace,rows,J,rj,rad⟩:=
    H.the_original_visible_ordinary_sheet_owns_a_native_chart_straightening_its_own_metric_gradient_and_reading_its_two_true_screen_labels_without_an_input_orbit_or_mark_at_full_original_smoothness_on_two_fixed_open_neighborhoods p hp hvis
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
  have fN:∀ᶠ y:SpaceTimeModel in 𝓝 0,ContDiffAt ℝ ∞ f y:=by
    obtain ⟨rad0,hr,hb,_⟩:=rig
    have zeroP:nullAreaGraphProjection (0:SpaceTimeModel)=0:=map_zero _
    have near:∀ᶠ y:SpaceTimeModel in 𝓝 0,nullAreaGraphProjection y∈ball 0 rad0:=nullAreaGraphProjection.continuous.continuousAt.eventually (zeroP.symm ▸ ball_mem_nhds 0 hr)
    filter_upwards [near] with y hy
    exact (PiLp.proj (𝕜:=ℝ) 2 (fun _:Fin 4=>ℝ) 0).contDiff.contDiffAt.sub ((hb.contDiffAt (isOpen_ball.mem_nhds hy)).comp y nullAreaGraphProjection.contDiff.contDiffAt)
  have wN:∀ᶠ y:SpaceTimeModel in 𝓝 0,ContDiffAt ℝ ∞ W y:=by
    filter_upwards [rcN,fN] with y ry fy
    exact (θ.contDiff.contDiffAt.comp y ry).prodMk ((π.contDiff.contDiffAt.comp y ry).prodMk fy)
  have wAt:∀ᶠ y in 𝓝 (U 0),ContDiffAt ℝ ∞ W y:=by rw [u0];exact wN
  have Wleft:U ∘ W=ᶠ[𝓝 (U 0)] id:=by rw [u0];exact left
  have uN:=a_fixed_open_room_of_all_orders_regularity_of_the_real_forward_chart_passes_to_its_same_inverse_on_one_fixed_open_target_room_without_intersecting_infinitely_many_order_dependent_neighborhoods W U 0 wAt (uc.of_le (by simp)) Wleft (right.mono fun _ h=>h.1)
  refine ⟨V,op,mem,D,rig,k,X,Y,W,U,kn,ne,screen,st,w0,u0,wc,uc,wN,uN,?_,?_,?_⟩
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
#print axioms EMClassification.ClassificationInput.the_native_original_ordinary_sheet_has_a_true_two_label_generator_chart_whose_full_zero_section_is_exactly_the_actual_horizon_at_full_original_smoothness_on_two_fixed_open_neighborhoods
