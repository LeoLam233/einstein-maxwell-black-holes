import TOD6_OTHER_END_ACTUAL_ON_EACH_ACTUAL_SELECTED_DOUBLE_HORIZON_SHEET_THE_ORIGINAL_ANGULAR_FOOT_AND_THE_NEGATIVE_RETURN_CLOCK_FORM_GENUINE_RECIPROCAL_SMOOTH_COORDINATES_FOR_THE_FLOW_OUT_OF_THE_REAL_COMMON_CORNER_R2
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

theorem a_continuous_physical_constraint_valid_in_one_selected_exterior_side_extends_to_the_actual_closure_of_that_same_side_on_one_unrestricted_neighboring_room
    {X Y:Type*} [TopologicalSpace X] [TopologicalSpace Y] (p:X) (V:Set X) (Q:X→Y) (K:Set Y) (k:IsClosed K)
    (room:∀ᶠ x in 𝓝 p,ContinuousAt Q x ∧ (x∈V→Q x∈K)):
    ∀ᶠ x in 𝓝 p,x∈closure V→Q x∈K:=by
  obtain ⟨U,within,op,base⟩:=mem_nhds_iff.mp room
  filter_upwards [op.mem_nhds base] with y hy
  intro inV
  have : NeBot (𝓝[V] y):=mem_closure_iff_nhdsWithin_neBot.mp inV
  have ht:Tendsto Q (𝓝[V] y) (𝓝 (Q y)):=(within hy).1.tendsto.mono_left nhdsWithin_le_nhds
  apply k.mem_of_tendsto ht
  have inside:∀ᶠ x in 𝓝[V] y,x∈U:=mem_nhdsWithin_of_mem_nhds (op.mem_nhds hy)
  filter_upwards [inside,self_mem_nhdsWithin] with x xu xv
  exact (within xu).2 xv

end
end EMClassification
#print axioms EMClassification.a_continuous_physical_constraint_valid_in_one_selected_exterior_side_extends_to_the_actual_closure_of_that_same_side_on_one_unrestricted_neighboring_room
