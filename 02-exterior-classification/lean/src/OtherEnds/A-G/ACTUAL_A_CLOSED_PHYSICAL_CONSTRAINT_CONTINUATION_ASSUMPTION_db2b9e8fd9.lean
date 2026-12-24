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

theorem continuous_closed_constraints_on_an_actual_open_positive_clock_half_hold_up_to_its_true_corner_on_a_single_original_product_neighborhood
    {V X:Type*} [TopologicalSpace V] [TopologicalSpace X] (y:V) (F:V×ℝ→X) (K:Set X) (closed:IsClosed K)
    (room:∀ᶠ b in 𝓝 (y,(0:ℝ)),ContinuousAt F b ∧ (0<b.2→F b∈K)):
    ∀ᶠ b in 𝓝 (y,(0:ℝ)),0≤b.2→F b∈K:=by
  obtain ⟨U,mem,op,center⟩:=mem_nhds_iff.mp room
  filter_upwards [op.mem_nhds center] with b hb
  intro pos
  rcases eq_or_lt_of_le pos with at0|strict
  · let l:=fun t:ℝ=>(b.1,t)
    have eq:l 0=b:=Prod.ext rfl at0
    have tend:Tendsto l (𝓝[>] (0:ℝ)) (𝓝 b):=by
      rw [←eq]
      exact ((continuous_const.prodMk continuous_id).tendsto (0:ℝ)).mono_left nhdsWithin_le_nhds
    have inU:=tend.eventually (op.mem_nhds hb)
    apply closed.mem_of_tendsto ((mem hb).1.tendsto.comp tend)
    filter_upwards [inU,self_mem_nhdsWithin] with t here above
    exact (mem here).2 above
  · exact (mem hb).2 strict
end
end EMClassification
#print axioms EMClassification.continuous_closed_constraints_on_an_actual_open_positive_clock_half_hold_up_to_its_true_corner_on_a_single_original_product_neighborhood
