import GEODESIC_ACTUAL_LIFTED_ENDPOINT_JET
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

omit [IsManifold STModel ∞ M] in
omit [ChartedSpace SpaceTimeModel M] in
theorem a_curve_in_the_closure_of_a_second_open_side_entering_a_region_on_which_all_original_interior_points_belong_to_the_first_side_produces_an_actual_shared_interior_approach
    (p:M)(U V E W:Set M)(openW:IsOpen W)(inV:V⊆E)(localSide:∀ᶠ q in 𝓝 p,q∈W→q∈E→q∈U)
    (c:ℝ→M)(c0:Tendsto c (𝓝[>] 0) (𝓝 p))(good:∀ᶠ t:ℝ in 𝓝[>] 0,c t∈closure V∩W):p∈closure (U∩V):=by
  rw [_root_.mem_closure_iff]
  intro A oa pa
  obtain ⟨B,bn,bo,pb⟩:=mem_nhds_iff.mp localSide
  have near:=c0.eventually ((oa.inter bo).mem_nhds (show p∈A∩B from ⟨pa,pb⟩))
  obtain ⟨t,⟨ct,w⟩,a,b⟩:=(good.and near).exists
  obtain ⟨q,⟨⟨qa,qb⟩,qw⟩,qv⟩:=(_root_.mem_closure_iff.mp ct) ((A∩B)∩W) ((oa.inter bo).inter openW) ⟨⟨a,b⟩,w⟩
  exact ⟨q,qa,(bn qb) qw (inV qv),qv⟩
end
end EMClassification
#print axioms EMClassification.a_curve_in_the_closure_of_a_second_open_side_entering_a_region_on_which_all_original_interior_points_belong_to_the_first_side_produces_an_actual_shared_interior_approach
