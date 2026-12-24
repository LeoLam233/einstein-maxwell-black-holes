import TOD4_S1_ACTUAL_DISTINGUISHED_CUT_COMPONENT_NATIVE_GERM
import TOD4_TOD5_S1_ACTUAL_THE_TRUE_CORNER_MAXIMUM_OF_TWO_ROOTS_HAS_ONE_CONNECTED_EXTERIOR_ROOM_AND_EVERY_EDGE_POINT_IS_APPROACHED_R2

open Set Filter Function Topology
open scoped Topology
namespace EMClassification.Tod4
noncomputable section

/-- Taking the distinguished component of the new graph
cannot manufacture an extra finite edge. At a labelled limit,
any true open original room whose exterior graph is connected
lies in that same component, with equality of both closures
as germs on the separated thickening. No ambient-identification
of two labels at a common physical point is involved. -/
theorem actualS1_distinguished_connected_component_keeps_whole_local_graph_and_its_same_separated_closure_germ
    {D X : Type*} [TopologicalSpace D] [TopologicalSpace X]
    (e : D→X) (G : Set D) (p : D) (pG : p∈G) (Gc : IsClosed G)
    (l : X) (W : Set X) (Wo : IsOpen W) (lW : l∈W)
    (h : l∈closure (e '' connectedComponentIn G p))
    (localRoom : IsPreconnected (G∩e⁻¹' W)) :
    let C := connectedComponentIn G p
    IsClosed C ∧ G∩e⁻¹' W⊆C ∧
      W∩e '' G=W∩e '' C ∧
      W∩closure (e '' G)=W∩closure (e '' C) := by
  intro C
  have Cp : p∈C := mem_connectedComponentIn pG
  have CG : C⊆G := connectedComponentIn_subset G p
  have CV : closure C⊆C :=
    isPreconnected_connectedComponentIn.closure.subset_connectedComponentIn
      (subset_closure Cp) (closure_minimal CG Gc)
  have Cc : IsClosed C := isClosed_of_closure_subset CV
  obtain ⟨z,Z,⟨q,Q,rfl⟩⟩ := mem_closure_iff_nhds.mp h W (Wo.mem_nhds lW)
  have R : G∩e⁻¹' W⊆C := by
    have A := localRoom.subset_connectedComponentIn ⟨CG Q,Z⟩ inter_subset_left
    rwa [←connectedComponentIn_eq Q] at A
  have E : W∩e '' G=W∩e '' C := by
    refine subset_antisymm ?_ (inter_subset_inter_right _ (image_mono CG))
    rintro _ ⟨Z,⟨a,A,rfl⟩⟩
    exact ⟨Z,⟨a,R ⟨A,Z⟩,rfl⟩⟩
  refine ⟨Cc,R,E,subset_antisymm ?_ (inter_subset_inter_right _ (closure_mono (image_mono CG)))⟩
  rintro x ⟨X,K⟩
  refine ⟨X,mem_closure_iff_nhds.mpr ?_⟩
  intro U Un
  obtain ⟨z',Z',Q'⟩ := mem_closure_iff_nhds.mp K (U∩W) (inter_mem Un (Wo.mem_nhds X))
  exact ⟨z',Z'.1,(show z'∈W∩e '' C by rw [←E]; exact ⟨Z'.2,Q'⟩).2⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_distinguished_connected_component_keeps_whole_local_graph_and_its_same_separated_closure_germ

