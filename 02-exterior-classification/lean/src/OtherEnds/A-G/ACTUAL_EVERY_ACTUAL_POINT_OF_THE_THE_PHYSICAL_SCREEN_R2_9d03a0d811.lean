import TOD6_OTHER_END_ACTUAL_THE_ORIGINAL_SMOOTH_HEIGHT_IN_THE_ACTUAL_FOUR_DIMENSIONAL_CHART_CUTS_OUT_THE_PHYSICAL_HORIZON_EXACTLY_AND_ITS_OWN_GRADIENT_ANNIHILATES_IT_ON_THE_WHOLE_SHEET_GERM_R3
import TOD6_HORIZON_ACTUAL_GRAPH_TANGENT_DEFINING_KERNEL
import TOD6_HORIZON_ACTUAL_AFFINE_METRIC_CONNECTION_SMOOTH_R2
import GEODESIC_ACTUAL_IMMERSION_KOSZUL_R6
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

theorem ClassificationInput.ActualHorizonGraphBox.the_true_zero_height_germ_itself_owns_its_original_smooth_graph_its_totally_geodesic_tangent_accelerations_and_every_radical_annihilator_needed_for_screen_descent
    {H:ClassificationInput (M:=M) (S:=S)} {p:M} {V:Set M} (D:H.ActualHorizonGraphBox p V) (rig:D.OriginalSmoothPhysicalHorizon):
    let G:=nullFluxBoxMetric (coordTensor H.g p) (extChartAt STModel p p) D.L
    let f:=horizonActualGraphDefining D.b
    let X:=fun u:SpaceModel=>fluxBoxFrame 1 (by norm_num) (D.b u,u)
    let P:=nullAreaGraphProjection
    ∀ᶠ y:SpaceTimeModel in 𝓝 0, f y=0 →
      X (P y)=y ∧ ContDiffAt ℝ ∞ X (P y) ∧ MetricJetAt G y ∧ (G y).det≠0 ∧
      (∀u v,chartB G y u v=chartB G y v u) ∧
      (∀v:SpaceModel,chartB G y (chartGradient G f y) (fderiv ℝ X (P y) v)=0) ∧
      (∀a b:SpaceModel,∃d:SpaceModel,fderiv ℝ X (P y) d=immersionSecond G X (P y) a b):=by
  let J:=fluxBoxFrame 1 (by norm_num)
  let X:=fun u:SpaceModel=>J (D.b u,u)
  let P:=nullAreaGraphProjection
  let G:=nullFluxBoxMetric (coordTensor H.g p) (extChartAt STModel p p) D.L
  let f:=horizonActualGraphDefining D.b
  obtain ⟨r,hr,hb,geo⟩:=rig
  have p0:P (0:SpaceTimeModel)=0:=P.map_zero
  have near:∀ᶠ y:SpaceTimeModel in 𝓝 0,P y∈ball (0:SpaceModel) r:=P.continuous.continuousAt.eventually (p0.symm ▸ ball_mem_nhds 0 hr)
  filter_upwards [near,closedBall_mem_nhds (0:SpaceTimeModel) D.radius_pos] with y hy bxy
  intro zero
  have eq:y 0=D.b (P y):=sub_eq_zero.mp zero
  have rebuild:X (P y)=y:=(congrArg (fun s:ℝ=>J (s,P y)) eq.symm).trans (nullAreaSpaceTime_vertical_base y)
  have bs:ContDiffAt ℝ ∞ D.b (P y):=hb.contDiffAt (isOpen_ball.mem_nhds hy)
  have Xs:ContDiffAt ℝ ∞ X (P y):=J.contDiff.contDiffAt.comp _ (bs.prodMk contDiffAt_id)
  have ht:=D.written_box y bxy
  have conn:=H.actual_horizon_affine_connection_and_jet p (extChartAt STModel p p) D.L ht
  have det:(G y).det≠0:=(nullArea_affineMetric_det_negative _ _ _ _ (actualWritten_lorentz_det_negative H.g H.lorentz p ht)).ne
  have symmetric:∀u v,chartB G y u v=chartB G y v u:=conn.1.symm
  refine ⟨rebuild,Xs,conn.2,det,symmetric,?_,(geo _ hy).2.1⟩
  intro a
  have kt:fderiv ℝ f (X (P y)) (fderiv ℝ X (P y) a)=0:=(horizon_written_graph_tangent_iff_defining_kernel D.b (bs.differentiableAt (by simp)) _).mp ⟨a,rfl⟩
  rw [rebuild] at kt
  exact (symmetric _ _).trans ((chartGradient_pair G f y (fderiv ℝ X (P y) a) (isUnit_iff_ne_zero.mpr det)).trans kt)
end
end EMClassification
#print axioms EMClassification.ClassificationInput.ActualHorizonGraphBox.the_true_zero_height_germ_itself_owns_its_original_smooth_graph_its_totally_geodesic_tangent_accelerations_and_every_radical_annihilator_needed_for_screen_descent
