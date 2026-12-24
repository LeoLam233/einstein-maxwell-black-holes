import TOD6_HORIZON_ACTUAL_LOG_DERIVATIVE_ORIGINAL_TIP_R4
import TOD6_HORIZON_ACTUAL_WRITTEN_NORMAL_TIP_SCREEN

open Set Filter Metric
open scoped Topology Manifold
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
/-- At each derivative point of an achronal future causal trace,
the true normal log's derivative lies in its positively oriented
radial line. No smoothness of the causal trace is needed here. -/
theorem ClassificationInput.actual_cut_lipschitz_trace_log_radial_derivative
    (H : ClassificationInput (M:=M) (S:=S)) (p : M)
    {O : Set SpaceTimeModel} (ho : O ⊆ (extChartAt STModel p).target)
    {z : SpaceTimeModel} {A : ActualChartIVP (coordTensor H.g p) O z}
    (B : ActualNormalBox A)
    (C : ChartCone (coordTensor H.g p) O (writtenTime H.timeDirection p))
    {x : SpaceTimeModel} (hx : x ∈ ball z B.r)
    {c : ℝ → SpaceTimeModel} {t : ℝ} {u : SpaceTimeModel}
    (hy : c t ∈ ball z B.r) (hc : HasDerivAt c u t)
    (hZero : (fun s => B.world x (c s)) =ᶠ[𝓝 t] fun _ => (0:ℝ))
    (hNull : chartB (coordTensor H.g p) (c t) (B.tip x (c t)) (B.tip x (c t)) = 0)
    (hF : chartB (coordTensor H.g p) (c t) (B.tip x (c t)) (writtenTime H.timeDirection p (c t)) < 0)
    (hU : ChartCausal (coordTensor H.g p) (writtenTime H.timeDirection p) (c t) u) :
    ∃ a : ℝ, 0 < a ∧ HasDerivAt (fun s => B.log x (c s)) (a • B.log x (c t)) t := by
  have hW := B.world_jet C.spray C.metric hx hy hc
  have hW0 := hW.congr_of_eventuallyEq hZero.symm
  have hOrt : chartB (coordTensor H.g p) (c t) (B.tip x (c t)) u = 0 := by
    have he := hW0.unique (hasDerivAt_const t (0:ℝ))
    linarith only [he]
  obtain ⟨a,ha,hu⟩ := H.actual_written_future_null_orthogonal_line p (c t) (ho (B.point_mem hy)) _ u hNull hU.1 hOrt hF hU.2
  have hPair : DifferentiableAt ℝ (fun w : GeodesicState => B.log w.1 w.2) (x,c t) :=
    (B.log_regular hx hy).differentiableAt (by norm_num)
  have hIn : DifferentiableAt ℝ (fun w : SpaceTimeModel => (x,w)) (c t) :=
    ((hasFDerivAt_const x (c t)).prodMk (hasFDerivAt_id (c t))).differentiableAt
  have hL : DifferentiableAt ℝ (B.log x) (c t) := hPair.comp _ hIn
  refine ⟨a,ha,?_⟩
  have hd := hL.hasFDerivAt.comp_hasDerivAt t hc
  simpa only [Function.comp_def,hu,map_smul,B.log_derivative_original_tip C.spray hx hy] using hd


end
end EMClassification
#print axioms EMClassification.ClassificationInput.actual_cut_lipschitz_trace_log_radial_derivative
