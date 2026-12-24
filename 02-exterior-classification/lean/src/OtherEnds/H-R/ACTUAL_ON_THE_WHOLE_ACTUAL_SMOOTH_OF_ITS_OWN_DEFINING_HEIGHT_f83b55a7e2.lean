import TOD6_ACTUAL_HORIZON_BOTH_SMOOTH_PHYSICAL_RIGIDITY_FROM_ORIGINAL_INPUT
import TOD6_ACTUAL_HORIZON_SMOOTH_PREGEODESIC_EXPANSION
import TOD6_OTHER_END_ACTUAL_IN_A_TRUE_LORENTZ_SCREEN_EVERY_NULL_ORTHOGONAL_VECTOR_IS_THE_SAME_RADICAL_LINE_AND_ITS_CURVATURE_COEFFICIENT_TRANSFERS_R3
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

theorem ClassificationInput.ActualHorizonGraphBox.every_null_tangent_to_the_actual_original_graph_is_pointwise_a_multiple_of_its_native_metric_gradient_on_one_open_sheet_patch
    {H:ClassificationInput (M:=M) (S:=S)} {p:M} {V:Set M} (D:H.ActualHorizonGraphBox p V)
    (regular:D.OriginalSmoothPhysicalHorizon):
    let z:=extChartAt STModel p p
    let G:=nullFluxBoxMetric (coordTensor H.g p) z D.L
    let f:=horizonActualGraphDefining D.b
    let X:=fun x:SpaceModel=>fluxBoxFrame 1 (by norm_num) (D.b x,x)
    ∀ᶠ x:SpaceModel in 𝓝 0,∀ v:SpaceTimeModel,
      fderiv ℝ f (X x) v=0 → chartB G (X x) v v=0 →
        ∃ a:ℝ,v=a • chartGradient G f (X x):=by
  dsimp only
  obtain ⟨r,hr,hb,rig⟩:=regular
  let z:=extChartAt STModel p p
  let G:=nullFluxBoxMetric (coordTensor H.g p) z D.L
  let f:=horizonActualGraphDefining D.b
  let E:=fluxBoxFrame 1 (by norm_num)
  let X:=fun x:SpaceModel=>E (D.b x,x)
  have x0:X 0=0:=by change E (D.b 0,0)=_;rw [D.center];exact E.map_zero
  have c:ContinuousAt X 0:=E.continuous.continuousAt.comp
    ((hb.continuousOn.continuousAt (isOpen_ball.mem_nhds (mem_ball_self hr))).prodMk continuousAt_id)
  have near:∀ᶠ x:SpaceModel in 𝓝 0,X x∈closedBall 0 D.R:=c.eventually (x0.symm ▸ closedBall_mem_nhds 0 D.radius_pos)
  filter_upwards [ball_mem_nhds (0:SpaceModel) hr,near] with x hx hd
  let y:=X x
  let B:=chartB G y
  let k:=chartGradient G f y
  have hz:=D.written_box (X x) hd
  have mt:MetricConnectionAt G y:=(H.actual_horizon_affine_connection_and_jet p z D.L hz).1
  have det:IsUnit (G y).det:=isUnit_iff_ne_zero.mpr
    (nullArea_affineMetric_det_negative _ _ _ _ (actualWritten_lorentz_det_negative H.g H.lorentz p hz)).ne
  have read(w:SpaceTimeModel):B k w=fderiv ℝ f y w:=(mt.symm _ _).trans (chartGradient_pair G f y w det)
  have db:DifferentiableAt ℝ D.b x:=(hb.contDiffAt (isOpen_ball.mem_nhds hx)).differentiableAt (by simp)
  have pair:B k (eAxis 0)=1:=(read _).trans (horizon_graph_gradient_defining_vertical_unit D.b x db)
  obtain ⟨A,ma⟩:=horizon_actual_affine_written_Lorentz_frame H.g H.lorentz p z y D.L hz
  obtain ⟨U,Z,screen⟩:=horizon_lightScreen_from_written_Lorentz_frame B A ma k
  intro v dh nul
  exact other_end_actual_lorentz_radical_retains_its_actual_multiple B k U Z v screen mt.symm (rig x hx).1
    (t:=eAxis 0) (by rw [pair];exact one_ne_zero) ((read _).trans dh) nul
end
end EMClassification
#print axioms EMClassification.ClassificationInput.ActualHorizonGraphBox.every_null_tangent_to_the_actual_original_graph_is_pointwise_a_multiple_of_its_native_metric_gradient_on_one_open_sheet_patch
