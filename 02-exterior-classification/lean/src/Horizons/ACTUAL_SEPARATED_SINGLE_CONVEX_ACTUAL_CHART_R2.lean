import TOD6_HORIZON_ACTUAL_SEPARATED_CONVEX_MODEL_COFINAL_R2
import TOD6_HORIZON_ACTUAL_SEPARATED_ORDINARY_SINGLE_BRANCH
open Set Filter
open scoped Topology
namespace EMClassification
noncomputable section
variable {X Y : Type*} [TopologicalSpace X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]

theorem original_local_branch_pair_of_one_convex_actual_chart
    (E : Set X) (p : X) (a : OpenPartialHomeomorph X Y) (hp : p ∈ a.source)
    (Q : Set Y) (hQ : IsOpen Q) (hQc : Convex ℝ Q)
    (h : ∀ x ∈ a.source, x ∈ E ↔ a x ∈ Q) :
    Nonempty (OriginalLocalExteriorBranchPair E p) := by
  let V := a.source ∩ a ⁻¹' Q
  have hVo : IsOpen V := a.continuousOn.isOpen_inter_preimage a.open_source hQ
  have hVE : V ⊆ E := fun x hx => (h x hx.1).mpr hx.2
  have hCV : E ∩ a.source ⊆ V := fun x hx => ⟨hx.2,(h x hx.2).mp hx.1⟩
  have hV : ∀ x ∈ a.source, x ∈ V ↔ a x ∈ Q := fun _ hx =>
    ⟨fun hw => hw.2,fun hw => ⟨hx,hw⟩⟩
  exact ⟨originalLocalExteriorBranchPairOfSingle E p V a.source
    (a.open_source.mem_nhds hp) hVo hVE hCV
    (original_corner_written_convex_model_cofinal_connected_refinements a Q hQc p hp V hV)⟩

end
end EMClassification
#print axioms EMClassification.original_local_branch_pair_of_one_convex_actual_chart