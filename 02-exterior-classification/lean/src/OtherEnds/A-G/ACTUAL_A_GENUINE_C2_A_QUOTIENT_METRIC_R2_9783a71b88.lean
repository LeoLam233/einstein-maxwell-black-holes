import TOD6_HORIZON_ACTUAL_CORNER_COVARIANT_SECOND_IMMERSION_CHAIN
import TOD6_HORIZON_GENERATOR_ACTUAL_FIXED_LINE_BARRIER_COMMUNICATION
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

theorem in_any_genuine_C2_reparametrization_of_an_original_totally_geodesic_graph_the_covariant_acceleration_of_every_transverse_line_remains_in_the_original_graph_tangent_space
    {E F:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (G:Cov2) (X:F→SpaceTimeModel) (u:E→F) (j:E→SpaceTimeModel) (p v:E)
    (X2:ContDiffAt ℝ (1+1) X (u p)) (u2:ContDiffAt ℝ (1+1) u p)
    (eq:j=ᶠ[𝓝 p] X ∘ u)
    (geo:∀a b:F,∃d:F,fderiv ℝ X (u p) d=immersionSecond G X (u p) a b):
    ∃d:F,fderiv ℝ X (u p) d=immersionA G j p v:=by
  have first:∀ᶠ y in 𝓝 p,fderiv ℝ (X ∘ u) y=(fderiv ℝ X (u y)).comp (fderiv ℝ u y):=by
    filter_upwards [u2.eventually (by decide),u2.continuousAt.eventually (X2.eventually (by decide))] with y uy xy
    exact fderiv_comp y (xy.differentiableAt (by decide)) (uy.differentiableAt (by decide))
  have second:=horizon_actual_full_hessian_comp_chain X u p v v X2 u2 first
  obtain ⟨U,inU,op,pU⟩:=_root_.mem_nhds_iff.mp eq
  have jets:fderiv ℝ j=ᶠ[𝓝 p] fderiv ℝ (X ∘ u):=by
    filter_upwards [op.mem_nhds pU] with y hy
    have same:j=ᶠ[𝓝 y] X ∘ u:=Filter.Eventually.mono (show ∀ᶠ z in 𝓝 y,z∈U from op.mem_nhds hy) (fun _ hz=>inU hz)
    exact same.fderiv_eq
  have law:immersionSecond G j p v v=immersionSecond G X (u p) (fderiv ℝ u p v) (fderiv ℝ u p v)+fderiv ℝ X (u p) (fderiv ℝ (fderiv ℝ u) p v v):=by
    rw [immersionSecond_apply,immersionSecond_apply,eq.self_of_nhds,eq.fderiv_eq,jets.fderiv_eq,second,first.self_of_nhds]
    simp only [ContinuousLinearMap.comp_apply,Function.comp_apply]
    abel
  obtain ⟨d,hd⟩:=geo (fderiv ℝ u p v) (fderiv ℝ u p v)
  refine ⟨d+fderiv ℝ (fderiv ℝ u) p v v,?_⟩
  rw [map_add,hd,←law,immersionSecond_diagonal]
end
end EMClassification
#print axioms EMClassification.in_any_genuine_C2_reparametrization_of_an_original_totally_geodesic_graph_the_covariant_acceleration_of_every_transverse_line_remains_in_the_original_graph_tangent_space
