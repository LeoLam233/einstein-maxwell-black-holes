import TOD6_HORIZON_ACTUAL_SEPARATED_ONE_CONVEX_CHART_PHYSICAL_BUFFER_R4
import TOD6_HORIZON_ACTUAL_SEPARATED_PERSISTENT_SINGLE_CHART_ATLAS_WINDOW_R3
open Set Filter Function
open scoped Topology
namespace EMClassification
noncomputable section
variable {X Y : Type*} [TopologicalSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]

theorem original_actual_one_convex_chart_produces_atlas_window
    (E : Set X) (p : X) (a : OpenPartialHomeomorph X Y) (hp : p ∈ a.source)
    (Q : Set Y) (hQo : IsOpen Q) (hQc : Convex ℝ Q)
    (h : ∀ x ∈ a.source, x ∈ E ↔ a x ∈ Q) :
    Nonempty (OriginalPersistentExteriorModelWindow E p) := by
  let V := a.source ∩ a ⁻¹' Q
  have hVo : IsOpen V := a.continuousOn.isOpen_inter_preimage a.open_source hQo
  have hVE : V ⊆ E := fun x hx => (h x hx.1).mpr hx.2
  have hCV : E ∩ a.source ⊆ V := fun x hx => ⟨hx.2,(h x hx.2).mp hx.1⟩
  have hV : ∀ x ∈ a.source, x ∈ V ↔ a x ∈ Q := fun _ hx =>
    ⟨fun hw => hw.2,fun hw => ⟨hx,hw⟩⟩
  refine original_actual_persistent_single_chart_supplies_model_window E a.source V
    a.open_source p hp ?_ a (closure Q) Subset.rfl ?_
  · intro q hq
    exact ⟨originalLocalExteriorBranchPairOfSingle E q V a.source
      (a.open_source.mem_nhds hq) hVo hVE hCV
      (original_corner_written_convex_model_cofinal_connected_refinements a Q hQc q hq V hV),rfl,rfl⟩
  · intro q hq
    exact original_written_chart_closure_reads_model_closure a Q hq

end
end EMClassification
#print axioms EMClassification.original_actual_one_convex_chart_produces_atlas_window