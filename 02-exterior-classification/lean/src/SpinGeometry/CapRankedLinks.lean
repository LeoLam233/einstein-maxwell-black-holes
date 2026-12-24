import C30RSeatSpin.CapEdgeLinks
import integration_tod3.SpinActualTheTwoNativeStereographicRoomsAndTheirOwnPuncturedOverlapMakeEachPhysicalAngularSphereSimplyConnected

/-! The local ranked link package required at every face of the explicit
end cap not contained in its boundary. These hypotheses are obtained,
not assumed. It does not assert the unconstructed link package in the
central manifold or across the physical joining sphere. -/
namespace EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open Set Function Metric Topology Tod4
open scoped Topology
noncomputable section

theorem every_two_vertex_face_through_the_apex_is_a_radial_edge
    (t:Finset Pr) (rank:t.card=2) (hit:none∈t) : ∃i b,t=capEdge i b := by
  have one:(t.erase none).card=1:=by rw [Finset.card_erase_of_mem hit,rank]
  obtain ⟨z,eq⟩:=Finset.card_eq_one.mp one
  have diff:z≠none:=by
    intro no
    subst z
    have bad:(none:Pr)∈t.erase none := eq ▸ Finset.mem_singleton_self _
    simpa using bad
  cases z with
  | none=>exact (diff rfl).elim
  | some p =>
    rcases p with ⟨i,b⟩
    exact ⟨i,b,(Finset.insert_erase hit).symm.trans (congrArg (insert none) eq)⟩

theorem the_actual_apex_link_is_simply_connected_and_locally_path_connected :
    SimplyConnectedSpace (actualSpinBarycentricUnderlying (apexLink actualSpinOctahedralComplex)) ∧
    LocallyPathConnectedSpace (actualSpinBarycentricUnderlying (apexLink actualSpinOctahedralComplex)) := by
  letI : Fact (Module.finrank ℝ SpaceModel=2+1):=⟨by simp [SpaceModel]⟩
  let n:Angle:=⟨endUnitAxis 0,by simpa only [Metric.mem_sphere,dist_zero_right] using Recovery.actual_recovery_end_axis_norm 0⟩
  letI : SimplyConnectedSpace Angle:=
    actual_spin_simple_connectivity_of_the_true_angular_sphere_with_its_two_real_stereographic_windows 2 (by decide) n
  obtain ⟨e,_⟩:=actual_octahedral_apex_link_is_the_whole_same_physical_angular_sphere
  refine ⟨e.symm.toHomotopyEquiv.simplyConnectedSpace,?_⟩
  letI : LocallyPathConnectedSpace Angle := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) Angle
  exact e.symm.isOpenEmbedding.locallyPathConnectedSpace

theorem original_cap_supplies_all_ranked_link_inputs_at_its_interior_simplices :
    (∀ s∈capK,∃t∈capK,t.card=4 ∧ s⊆t) ∧
    (∀ t:Finset Pr,t∈capK→t.card=3→none∈t→
      Nonempty (actualSpinBarycentricUnderlying (geometricLink capK t)≃Fin 2)) ∧
    (∀ t:Finset Pr,t∈capK→t.card=2→none∈t→
      PreconnectedSpace (actualSpinBarycentricUnderlying (geometricLink capK t))) ∧
    (∀ t:Finset Pr,t∈capK→t.card=1→none∈t→
      LocallyPathConnectedSpace (actualSpinBarycentricUnderlying (geometricLink capK t)) ∧
      SimplyConnectedSpace (actualSpinBarycentricUnderlying (geometricLink capK t))) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro s hs
    obtain ⟨σ,inc⟩:=(octa_solid_faces_are_exactly_the_subfaces_of_eight_tetrahedra s).1 hs
    exact ⟨octTetra σ,(octa_solid_faces_are_exactly_the_subfaces_of_eight_tetrahedra _).2 ⟨σ,Finset.Subset.rfl⟩,
      oct_tetra_size σ,inc⟩
  · intro t ht tri ap
    obtain ⟨_,f,_⟩:=actual_interior_triangle_link_is_its_two_opposite_physical_angular_vertices t ht tri ap
    exact ⟨f.symm.trans (Fintype.equivFinOfCardEq (show Fintype.card Bool=2 by decide))⟩
  · intro t _ two ap
    obtain ⟨i,b,rfl⟩:=every_two_vertex_face_through_the_apex_is_a_radial_edge t two ap
    letI:=complete_actual_radial_edge_link_is_path_connected i b
    infer_instance
  · intro t _ rank hit
    obtain ⟨j,rfl⟩:=Finset.card_eq_one.mp rank
    have h:none=j:=Finset.mem_singleton.mp hit
    subst j
    exact ⟨the_actual_apex_link_is_simply_connected_and_locally_path_connected.2,
      the_actual_apex_link_is_simply_connected_and_locally_path_connected.1⟩

#print axioms the_actual_apex_link_is_simply_connected_and_locally_path_connected
#print axioms original_cap_supplies_all_ranked_link_inputs_at_its_interior_simplices
end
end EMClassification.Tod3.SpinObstruction.C30RSeatSpin