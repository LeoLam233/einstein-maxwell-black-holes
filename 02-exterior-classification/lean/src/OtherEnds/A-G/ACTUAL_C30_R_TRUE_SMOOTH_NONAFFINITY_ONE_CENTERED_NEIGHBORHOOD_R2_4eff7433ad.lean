import TOD6_HORIZON_ACTUAL_SMOOTH_GRAPH_GERM_EXTENSION_R2
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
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

theorem actual_affine_local_coefficient_extension_on_finite_dimensional_space
    {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (κ:E→ℝ) (h:∀ᶠ z in 𝓝 (0:E),ContDiffAt ℝ ∞ κ z):
    ∃ K:E→ℝ,ContDiff ℝ ∞ K ∧ K=ᶠ[𝓝 0] κ:=by
  obtain ⟨O,c,op,inc⟩:=_root_.mem_nhds_iff.mp h
  obtain ⟨R,hR,sub⟩:=Metric.nhds_basis_closedBall.mem_iff.mp (op.mem_nhds inc)
  let χ:ContDiffBump (0:E):=⟨R/2,R,by positivity,by linarith⟩
  let K:=fun z:E=>χ z*κ z
  have supp:Function.support K⊆closedBall (0:E) R:=by
    intro z hz
    rw [←χ.tsupport_eq]
    exact subset_tsupport χ (fun hz' => hz (by simp [K,hz']))
  have smooth:ContDiff ℝ ∞ K:=nullArea_contDiff_of_support_inside isClosed_closedBall sub supp
    (fun z hz=>χ.contDiff.contDiffAt.mul (c hz))
  refine ⟨K,smooth,?_⟩
  filter_upwards [Metric.ball_mem_nhds (0:E) (half_pos hR)] with z hz
  change χ z*κ z=κ z
  rw [χ.one_of_mem_closedBall (ball_subset_closedBall hz),one_mul]
end
end EMClassification
#print axioms EMClassification.actual_affine_local_coefficient_extension_on_finite_dimensional_space
