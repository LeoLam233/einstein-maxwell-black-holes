import TOD6_OTHER_END_ACTUAL_THE_ORIGINAL_STATIONARY_GENERATOR_IN_ITS_ACTUAL_MANIFOLD_CHART_IS_SMOOTH_OF_ALL_ORDERS_AT_EVERY_TRUE_CHART_TARGET_EVENT
import TOD6_OTHER_END_ACTUAL_THE_ORIGINAL_COMPLETE_STATIONARY_FLOW_READ_IN_ANY_ONE_ACTUAL_CHART_HAS_ITS_TRUE_PHYSICAL_KILLING_VELOCITY_AT_EVERY_NATIVE_TIME_R3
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

theorem ClassificationInput.one_fixed_true_spacetime_chart_carries_the_original_stationary_Killing_ode_simultaneously_for_all_nearby_initial_points_and_a_common_two_sided_time_interval
    (H:ClassificationInput (M:=M) (S:=S)) (p:M) (z:SpaceTimeModel) (hz:z∈(extChartAt STModel p).target):
    let e:=extChartAt STModel p
    let K:=Tod4.writtenGenerator H.flow p
    ∃d>0,∀w∈ball z d,w∈e.target ∧ ∀t∈Ioo (-d) d, H.flow.eval t (e.symm w)∈e.source ∧
      HasDerivAt (fun s:ℝ=>e (H.flow.eval s (e.symm w))) (K (e (H.flow.eval t (e.symm w)))) t:=by
  let e:=extChartAt STModel p
  let K:=Tod4.writtenGenerator H.flow p
  let c:=fun v:SpaceTimeModel×ℝ=>H.flow.eval v.2 (e.symm v.1)
  have start:c (z,0)=e.symm z:=H.flow.zero _
  have j:ContinuousAt e.symm z:=(continuousOn_extChartAt_symm p).continuousAt ((isOpen_extChartAt_target p).mem_nhds hz)
  have j0:Tendsto (fun y:SpaceTimeModel=>e.symm y) (𝓝 z) (𝓝 (e.symm z)):=j.tendsto
  have k0:ContinuousAt (fun v:SpaceTimeModel×ℝ=>e.symm v.1) (z,(0:ℝ)):=j0.comp (continuous_fst.tendsto (z,(0:ℝ)))
  have k1:ContinuousAt (fun v:SpaceTimeModel×ℝ=>(v.2,e.symm v.1)) (z,(0:ℝ)):=continuousAt_snd.prodMk k0
  have native:ContinuousAt (fun a:ℝ×M=>H.flow.eval a.1 a.2) ((0:ℝ),e.symm z):=H.flow_smooth.continuous.continuousAt
  have ca:ContinuousAt c (z,(0:ℝ)):=native.tendsto.comp k1.tendsto
  have seen:∀ᶠ v in 𝓝 (z,(0:ℝ)), c v∈e.source:=ca.eventually ((isOpen_extChartAt_source p).mem_nhds (start.symm ▸ e.map_target hz))
  have good:∀ᶠ v in 𝓝 (z,(0:ℝ)),v.1∈e.target ∧ c v∈e.source:=(continuousAt_fst.eventually ((isOpen_extChartAt_target p).mem_nhds hz)).and seen
  obtain ⟨d,hd,rest⟩:=Metric.nhds_basis_ball.mem_iff.mp good
  have inRoom{w:SpaceTimeModel}{t:ℝ}(h:w∈ball z d)(ht:t∈Ioo (-d) d):(w,t)∈ball (z,(0:ℝ)) d:=by
    change max (dist w z) (dist t 0)<d
    exact max_lt_iff.mpr ⟨h,by rwa [Real.dist_eq,sub_zero,abs_lt]⟩
  change ∃d>0,∀w∈ball z d,w∈e.target ∧ ∀t∈Ioo (-d) d, c (w,t)∈e.source ∧ HasDerivAt (fun s:ℝ=>e (c (w,s))) (K (e (c (w,t)))) t
  refine ⟨d,hd,?_⟩
  intro w hw
  refine ⟨(rest (inRoom hw (show (0:ℝ)∈Ioo (-d) d from ⟨neg_lt_zero.mpr hd,hd⟩))).1,?_⟩
  intro t ht
  have src:= (rest (inRoom hw ht)).2
  have deriv:=H.the_native_stationary_curve_in_any_actual_spacetime_chart_has_its_true_physical_Killing_velocity_at_every_time_inside_that_chart p (e.symm w) t src
  have val:K (e (c (w,t)))=chartForward p (c (w,t)) (H.T (c (w,t))):=by
    have f:=H.norm_original_generator_is_same_T p (e.map_source src)
    change K (e (c (w,t)))=chartForward p (e.symm (e (c (w,t)))) (H.T (e.symm (e (c (w,t))))) at f
    rwa [e.left_inv src] at f
  exact ⟨src,val.symm ▸ deriv⟩
end
end EMClassification
#print axioms EMClassification.ClassificationInput.one_fixed_true_spacetime_chart_carries_the_original_stationary_Killing_ode_simultaneously_for_all_nearby_initial_points_and_a_common_two_sided_time_interval
