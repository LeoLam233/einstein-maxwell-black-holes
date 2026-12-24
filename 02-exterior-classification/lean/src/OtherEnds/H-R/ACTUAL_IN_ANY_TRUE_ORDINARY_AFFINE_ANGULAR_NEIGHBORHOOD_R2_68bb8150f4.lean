import GEODESIC_ACTUAL_IMMERSION_KOSZUL_R6
import TOD6_AFFINE_METRIC_SMOOTH
import TOD6_OTHER_END_ACTUAL_THE_ORIGINAL_ORDINARY_HORIZON_HAS_ITS_ALL_ORDERS_PHYSICAL_CHART_WHOSE_ACTUAL_ZERO_FACE_IS_THE_TRUE_SHEET_AND_WHOSE_ANGULAR_ROWS_ARE_THE_TRUE_METRIC_SCREEN_R2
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

theorem ClassificationInput.ActualHorizonGraphBox.the_original_metric_restricted_to_the_genuine_two_angular_columns_of_one_fixed_smooth_foliation_room_is_smooth_to_every_order_on_one_common_open_angular_neighborhood
    {H:ClassificationInput (M:=M) (S:=S)} {p:M} {V:Set M} (D:H.ActualHorizonGraphBox p V)
    (j:ℝ×(ℝ×ℝ)→SpaceTimeModel) (j0:j 0=0) (smooth:∀ᶠ y in 𝓝 (0:ℝ×(ℝ×ℝ)),ContDiffAt ℝ ∞ j y):
    let G:=nullFluxBoxMetric (coordTensor H.g p) (extChartAt STModel p p) D.L
    ∀ᶠ b in 𝓝 (0:ℝ×ℝ),∀v w:ℝ×ℝ,ContDiffAt ℝ ∞ (fun u:ℝ×ℝ=>immersionMetric G j (0,u) (0,v) (0,w)) b:=by
  let e:=extChartAt STModel p
  let G:=nullFluxBoxMetric (coordTensor H.g p) (e p) D.L
  let I:=fun u:ℝ×ℝ=>((0:ℝ),u)
  have i0:I 0=0:=rfl
  have it:Tendsto I (𝓝 0) (𝓝 0):=i0 ▸ (continuous_const.prodMk continuous_id).continuousAt.tendsto
  have tj:Tendsto j (𝓝 0) (𝓝 0):=j0 ▸ smooth.self_of_nhds.continuousAt.tendsto
  obtain ⟨O,inO,op,mem⟩:=_root_.mem_nhds_iff.mp smooth
  have jO:ContDiffOn ℝ ∞ j O:=fun y hy=>(show ContDiffAt ℝ ∞ j y from inO hy).contDiffWithinAt
  have dO:ContDiffOn ℝ ∞ (fderiv ℝ j) O:=jO.fderiv_of_isOpen op (by simp)
  have near:∀ᶠ q in 𝓝 (0:ℝ×(ℝ×ℝ)),q∈O:=op.mem_nhds mem
  have valid:∀ᶠ q in 𝓝 (0:ℝ×(ℝ×ℝ)),j q∈closedBall (0:SpaceTimeModel) D.R:=tj.eventually (closedBall_mem_nhds _ D.radius_pos)
  filter_upwards [it.eventually near,it.eventually valid] with b hb ha
  intro v w
  have sJ:ContDiffAt ℝ ∞ j (I b):=inO hb
  have sD:=dO.contDiffAt (op.mem_nhds hb)
  have position:ContDiffAt ℝ ∞ (fun q:ℝ×(ℝ×ℝ)=>e p+D.L (j q)) (I b):=contDiffAt_const.add (D.L.contDiff.contDiffAt.comp _ sJ)
  let P:=fun q:ℝ×(ℝ×ℝ)=>e p+D.L (j q)
  have here:ContDiffAt ℝ ∞ (chartB (coordTensor H.g p)) (P (I b)):=(actualChartB_smooth H.g H.g_smooth p).contDiffAt ((isOpen_extChartAt_target p).mem_nhds (D.written_box (j (I b)) ha))
  have pos:ContDiffAt ℝ ∞ P (I b):=position
  have gm:ContDiffAt ℝ ∞ (fun q:ℝ×(ℝ×ℝ)=>chartB (coordTensor H.g p) (e p+D.L (j q))) (I b):=
    here.comp (I b) pos
  have columns(a:ℝ×ℝ):ContDiffAt ℝ ∞ (fun q:ℝ×(ℝ×ℝ)=>D.L (fderiv ℝ j q (0,a))) (I b):=D.L.contDiff.contDiffAt.comp _ (sD.clm_apply contDiffAt_const)
  have eq:(fun q:ℝ×(ℝ×ℝ)=>immersionMetric G j q (0,v) (0,w))=
      fun q=>chartB (coordTensor H.g p) (e p+D.L (j q)) (D.L (fderiv ℝ j q (0,v))) (D.L (fderiv ℝ j q (0,w))):=by
    funext q;apply nullFluxBoxMetric_bilinear
  have metric:ContDiffAt ℝ ∞ (fun q:ℝ×(ℝ×ℝ)=>immersionMetric G j q (0,v) (0,w)) (I b):=by
    rw [eq];exact (gm.clm_apply (columns v)).clm_apply (columns w)
  exact metric.comp b (contDiffAt_const.prodMk contDiffAt_id)
end
end EMClassification
#print axioms EMClassification.ClassificationInput.ActualHorizonGraphBox.the_original_metric_restricted_to_the_genuine_two_angular_columns_of_one_fixed_smooth_foliation_room_is_smooth_to_every_order_on_one_common_open_angular_neighborhood
