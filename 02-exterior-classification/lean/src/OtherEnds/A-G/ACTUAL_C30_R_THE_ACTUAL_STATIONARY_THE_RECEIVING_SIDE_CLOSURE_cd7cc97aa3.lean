import TOD6_HORIZON_ACTUAL_SEPARATED_ORIGINAL_FIXED_STATIONARY_ACTION_R3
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

theorem ClassificationInput.the_original_stationary_transport_of_a_true_exterior_side_germ_carries_its_actual_closed_face_locally_into_the_closed_side_chosen_by_the_transported_label
    (H:ClassificationInput (M:=M) (S:=S))(s:ℝ)(l:OriginalExteriorSideGerm (originalExteriorSideLabels H.outside))(U V:Set M)
    (src:l.germ=𝓝[U] l.point)(tgt:(H.actualSeparatedStationaryHomeomorph s l).germ=𝓝[V] (H.flow.eval s l.point)):
    ∀ᶠ m in 𝓝 l.point,m∈closure U→H.flow.eval s m∈closure V:=by
  let f:=H.flow.eval s
  have tr:Filter.map f (𝓝[U] l.point)=𝓝[V] (f l.point):=by
    rw [←src]
    exact tgt
  have first:∀ᶠ m in 𝓝[U] l.point,f m∈V:=by
    change V∈Filter.map f (𝓝[U] l.point)
    rw [tr]
    exact self_mem_nhdsWithin
  have raw:∀ᶠ m in 𝓝 l.point,m∈U→f m∈V:=eventually_nhdsWithin_iff.mp first
  obtain ⟨O,sub,op,atp⟩:=_root_.mem_nhds_iff.mp raw
  have inc:O∩U⊆f ⁻¹' closure V:=fun x h=>subset_closure (sub h.1 h.2)
  have whole:closure (O∩U)⊆f ⁻¹' closure V:=closure_minimal inc (isClosed_closure.preimage (H.metric_stationary s).1.continuous)
  filter_upwards [op.mem_nhds atp] with m mo
  intro cl
  apply whole
  apply mem_closure_iff_nhds.mpr
  intro T hT
  obtain ⟨w,wo,wu⟩:=mem_closure_iff_nhds.mp cl (T∩O) (inter_mem hT (op.mem_nhds mo))
  exact ⟨w,wo.1,wo.2,wu⟩
end
end EMClassification
#print axioms EMClassification.ClassificationInput.the_original_stationary_transport_of_a_true_exterior_side_germ_carries_its_actual_closed_face_locally_into_the_closed_side_chosen_by_the_transported_label
