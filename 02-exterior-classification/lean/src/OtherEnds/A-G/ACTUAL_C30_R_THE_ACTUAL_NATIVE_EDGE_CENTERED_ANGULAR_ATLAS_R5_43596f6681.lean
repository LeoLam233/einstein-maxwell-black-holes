import TOD6_OTHER_END_ACTUAL_C30R_SAME_ACTUAL_FINITE_EDGE_SELECTS_THE_ORIGINAL_PHYSICAL_CHART_AT_EACH_CENTRE_R3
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

omit [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M] in
theorem the_actual_embedding_of_the_selected_ordinary_edge_into_its_original_spacetime_is_smooth_in_the_same_native_centered_atlas
    {X:Type*}[TopologicalSpace X][ChartedSpace (ℝ×ℝ) X][IsManifold 𝓘(ℝ,ℝ×ℝ) ∞ X]
    (q:X→M)(e:X→OpenPartialHomeomorph X (ℝ×ℝ))
    (chart:∀i,chartAt (ℝ×ℝ) i=e i)
    (tgt:∀i y,y∈(e i).target→ContMDiffAt 𝓘(ℝ,ℝ×ℝ) STModel ∞ (q∘(e i).symm) y):
    ContMDiff 𝓘(ℝ,ℝ×ℝ) STModel ∞ q:=by
  intro x
  let A:=e x
  have own:x∈A.source:=by change x∈(e x).source;rw [←chart x];exact mem_chart_source (ℝ×ℝ) x
  have reg:ContMDiffOn 𝓘(ℝ,ℝ×ℝ) 𝓘(ℝ,ℝ×ℝ) ∞ A A.source:=by
    change ContMDiffOn _ _ _ (e x) (e x).source
    rw [←chart x]
    exact contMDiffOn_chart (I:=𝓘(ℝ,ℝ×ℝ)) (x:=x)
  have ge:q=ᶠ[𝓝 x](q∘A.symm)∘A:=by
    filter_upwards [A.open_source.mem_nhds own] with z hz
    exact congrArg q (A.left_inv hz).symm
  exact ((tgt x (A x) (A.map_source own)).comp x (reg.contMDiffAt (A.open_source.mem_nhds own))).congr_of_eventuallyEq ge
end
end EMClassification
#print axioms EMClassification.the_actual_embedding_of_the_selected_ordinary_edge_into_its_original_spacetime_is_smooth_in_the_same_native_centered_atlas
