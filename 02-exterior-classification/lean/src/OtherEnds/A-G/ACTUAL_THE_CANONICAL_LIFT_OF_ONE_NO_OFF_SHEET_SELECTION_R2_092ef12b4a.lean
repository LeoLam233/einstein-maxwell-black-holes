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

theorem extending_a_continuous_map_on_a_subset_by_its_own_marked_value_preserves_continuity_at_that_actual_mark_without_any_retraction
    {X Y:Type*} [TopologicalSpace X] [TopologicalSpace Y] (S:Set X) (p:X) (hp:p∈S) (F:S→Y)
    (hc:ContinuousAt F ⟨p,hp⟩):
    ∃T:X→Y,T p=F ⟨p,hp⟩ ∧ ContinuousAt T p ∧ ∀q (hq:q∈S),T q=F ⟨q,hq⟩:=by
  classical
  let T:=fun q:X=>if h:q∈S then F ⟨q,h⟩ else F ⟨p,hp⟩
  have exactT(q:X)(h:q∈S):T q=F ⟨q,h⟩:=by simp [T,h]
  refine ⟨T,exactT p hp,?_,exactT⟩
  change Tendsto T (𝓝 p) (𝓝 (T p))
  rw [exactT p hp]
  intro W hw
  have inner:T ⁻¹' W∈𝓝[S] p:=by
    rw [←map_nhds_subtype_val (⟨p,hp⟩:S)]
    change ∀ᶠ q:S in 𝓝 ⟨p,hp⟩,T q.val∈W
    have yes:∀ᶠ q:S in 𝓝 ⟨p,hp⟩,F q∈W:=hc hw
    exact yes.mono (fun q h=>by rw [exactT q.val q.property];exact h)
  obtain ⟨U,here,sub⟩:=mem_nhdsWithin_iff_exists_mem_nhds_inter.mp inner
  change ∀ᶠ q in 𝓝 p,T q∈W
  filter_upwards [here] with q inside
  by_cases hh:q∈S
  · exact sub ⟨inside,hh⟩
  · simpa [T,hh] using mem_of_mem_nhds hw
end
end EMClassification
#print axioms EMClassification.extending_a_continuous_map_on_a_subset_by_its_own_marked_value_preserves_continuity_at_that_actual_mark_without_any_retraction
