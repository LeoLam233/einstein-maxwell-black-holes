import TOD6_ACTUAL_HORIZON_BOX_FRONTIER_GRAPH_R3
import TOD6_OTHER_END_ACTUAL_ON_THE_WHOLE_ACTUAL_SMOOTH_HORIZON_GRAPH_NEAR_A_VISIBLE_ORIGINAL_EVENT_EVERY_NATIVE_NULL_TANGENT_IS_A_MULTIPLE_OF_THE_TRUE_METRIC_GRADIENT_OF_ITS_OWN_DEFINING_HEIGHT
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

theorem ClassificationInput.ActualHorizonGraphBox.the_true_four_dimensional_height_is_a_regular_defining_function_for_the_physical_horizon_and_its_metric_gradient_is_tangent_along_the_full_germ_at_full_original_smoothness
    {H:ClassificationInput (M:=M) (S:=S)} {p:M} {V:Set M} (D:H.ActualHorizonGraphBox p V)
    (rig:D.OriginalSmoothPhysicalHorizon):
    let e:=extChartAt STModel p
    let G:=nullFluxBoxMetric (coordTensor H.g p) (e p) D.L
    let f:=horizonActualGraphDefining D.b
    f 0=0 ∧ ContDiffAt ℝ ∞ f 0 ∧ ∀ᶠ y:SpaceTimeModel in 𝓝 0,
      ((e.symm (e p+D.L y)∈H.HplusClosed) ↔ f y=0) ∧
      (f y=0 → fderiv ℝ f y (chartGradient G f y)=0):=by
  let e:=extChartAt STModel p
  let G:=nullFluxBoxMetric (coordTensor H.g p) (e p) D.L
  let f:=horizonActualGraphDefining D.b
  let J:=fluxBoxFrame 1 (by norm_num)
  obtain ⟨r,hr,hb,geom⟩:=rig
  have π0:nullAreaGraphProjection (0:SpaceTimeModel)=0:=map_zero _
  have f0:f 0=0:=by change (0:SpaceTimeModel) 0-D.b (nullAreaGraphProjection 0)=0;rw [π0,D.center];simp only [PiLp.zero_apply,sub_zero]
  have bc:ContDiffAt ℝ ∞ D.b (nullAreaGraphProjection (0:SpaceTimeModel)):=by
    rw [π0]
    exact hb.contDiffAt (isOpen_ball.mem_nhds (mem_ball_self hr))
  have fc:ContDiffAt ℝ ∞ f 0:=(PiLp.proj (𝕜:=ℝ) 2 (fun _:Fin 4=>ℝ) 0).contDiff.contDiffAt.sub
    (bc.comp 0 nullAreaGraphProjection.contDiff.contDiffAt)
  have near:∀ᶠ y:SpaceTimeModel in 𝓝 0,nullAreaGraphProjection y∈ball 0 r:=
    nullAreaGraphProjection.continuous.continuousAt.eventually (π0.symm ▸ ball_mem_nhds 0 hr)
  refine ⟨f0,fc,?_⟩
  filter_upwards [near,ball_mem_nhds (0:SpaceTimeModel) D.radius_pos] with y hy hD
  have reconstruct:J (y 0,nullAreaGraphProjection y)=y:=nullAreaSpaceTime_vertical_base y
  have frame:=D.actual_box_horizon_frontier_exact_graph (y 0,nullAreaGraphProjection y) (reconstruct.symm ▸ hD)
  change (e.symm (e p+D.L (J (y 0,nullAreaGraphProjection y)))∈H.HplusClosed ↔ y 0=D.b (nullAreaGraphProjection y)) at frame
  rw [reconstruct] at frame
  refine ⟨frame.trans (sub_eq_zero.symm),?_⟩
  intro zero
  have eq:y 0=D.b (nullAreaGraphProjection y):=sub_eq_zero.mp zero
  have hpoint:J (D.b (nullAreaGraphProjection y),nullAreaGraphProjection y)=y:=by rw [←eq];exact reconstruct
  have hnull:chartB G y (chartGradient G f y) (chartGradient G f y)=0:=by
    have n:=(geom _ hy).1
    let w:=J (D.b (nullAreaGraphProjection y),nullAreaGraphProjection y)
    have nn:chartB G w (chartGradient G f w) (chartGradient G f w)=0:=n
    have ew:w=y:=hpoint
    rwa [ew] at nn
  have src:=D.written_box y (ball_subset_closedBall hD)
  have det:IsUnit (G y).det:=isUnit_iff_ne_zero.mpr
    (nullArea_affineMetric_det_negative _ _ _ _ (actualWritten_lorentz_det_negative H.g H.lorentz p src)).ne
  exact (chartGradient_pair G f y (chartGradient G f y) det).symm.trans hnull
end
end EMClassification
#print axioms EMClassification.ClassificationInput.ActualHorizonGraphBox.the_true_four_dimensional_height_is_a_regular_defining_function_for_the_physical_horizon_and_its_metric_gradient_is_tangent_along_the_full_germ_at_full_original_smoothness
