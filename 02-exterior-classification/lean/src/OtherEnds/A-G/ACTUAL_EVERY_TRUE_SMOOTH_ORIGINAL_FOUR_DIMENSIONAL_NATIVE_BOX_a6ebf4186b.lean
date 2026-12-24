import TOD6_HORIZON_ACTUAL_WRITTEN_GRADIENT_SMOOTH_R4
import TOD6_HORIZON_ACTUAL_AFFINE_METRIC_CONNECTION_SMOOTH_R2
import TOD6_HORIZON_ACTUAL_CORNER_GAMMA_LOCAL_SMOOTH_EXTENSION_R2
import TOD6_ACTUAL_HORIZON_BOTH_SMOOTH_PHYSICAL_RIGIDITY_FROM_ORIGINAL_INPUT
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

theorem ClassificationInput.ActualHorizonGraphBox.the_exact_true_null_gradient_field_owns_an_original_smooth_four_dimensional_extension_equal_on_a_whole_native_box
    {H:ClassificationInput (M:=M) (S:=S)} {p:M} {V:Set M} (D:H.ActualHorizonGraphBox p V)
    (regular:D.OriginalSmoothPhysicalHorizon):
    let z:=extChartAt STModel p p
    let G:=nullFluxBoxMetric (coordTensor H.g p) z D.L
    let f:=horizonActualGraphDefining D.b
    ∃ (a:ℝ) (K:SpaceTimeModel→SpaceTimeModel),0<a ∧ ContDiff ℝ ∞ K ∧
      (∀ x∈closedBall 0 a,z+D.L x∈(extChartAt STModel p).target) ∧
      EqOn K (chartGradient G f) (closedBall 0 a):=by
  dsimp only
  let z:=extChartAt STModel p p
  let G:=nullFluxBoxMetric (coordTensor H.g p) z D.L
  let e:=extChartAt STModel p
  let g:=fun q:SpaceTimeModel=>z+D.L q
  let O:=g ⁻¹' e.target
  obtain ⟨r,hr,sm,_⟩:=regular
  let W:=O ∩ (nullAreaGraphProjection ⁻¹' ball (0:SpaceModel) r)
  have go:Continuous g:=continuous_const.add D.L.continuous
  have op:IsOpen O:=(isOpen_extChartAt_target p).preimage go
  have wo:IsOpen W:=op.inter (isOpen_ball.preimage nullAreaGraphProjection.continuous)
  have center:0∈W:=by
    constructor
    · change z+D.L 0∈e.target
      rw [map_zero,add_zero];exact e.map_source (mem_extChartAt_source p)
    · change nullAreaGraphProjection (0:SpaceTimeModel)∈ball 0 r
      rw [map_zero];exact mem_ball_self hr
  have hf:ContDiffOn ℝ ∞ (horizonActualGraphDefining D.b) W:=by
    have hb:ContDiffOn ℝ ∞ (D.b ∘ nullAreaGraphProjection) W:=
      sm.comp nullAreaGraphProjection.contDiff.contDiffOn (fun _ hw=>hw.2)
    exact (PiLp.proj (𝕜:=ℝ) 2 (fun _ : Fin 4=>ℝ) 0).contDiff.contDiffOn.sub hb
  have hG:=horizon_actual_affineMetric_smooth_on_written_domain H.g H.g_smooth p z D.L
  have grad:ContDiffOn ℝ ∞ (chartGradient G (horizonActualGraphDefining D.b)) W:=
    horizon_written_gradient_smooth_on_regular_domain G wo (fun i j=>(hG i j).mono inter_subset_left)
      (fun y hy=>(nullArea_affineMetric_det_negative _ _ _ _ (actualWritten_lorentz_det_negative H.g H.lorentz p hy.1)).ne)
      (horizonActualGraphDefining D.b) hf
  obtain ⟨a,ha,K,sk,sub,eq⟩:=horizon_original_chart_smooth_operator_extension _ W wo 0 center grad
  exact ⟨a,K,ha,sk,fun y hy=>(sub hy).1,eq⟩
end
end EMClassification
#print axioms EMClassification.ClassificationInput.ActualHorizonGraphBox.the_exact_true_null_gradient_field_owns_an_original_smooth_four_dimensional_extension_equal_on_a_whole_native_box
