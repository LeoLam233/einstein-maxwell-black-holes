import integration_tod3.SpinActualClosedBarycentricCellsReduceAllNativeLocalObstructionDataToTheirExactCombinatorialLinks

/-! Subordination is checked on the *closed* geometric stars. Their
native representation is the union of the actual same cofaces, so
the condition cannot silently enlarge a selected old chart. The
whole open star at a vertex is contained in its own closed star.
Under any true realization preserving each closed face, the same
closed stars are carried exactly, point for point. -/
namespace EMClassification.Tod3.SpinObstruction
open Set Function Filter Topology
open scoped Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4600000

variable {B E J : Type*} [TopologicalSpace B] [TopologicalSpace E] [Fintype J] [DecidableEq J]

def actualSpinClosedGeometricVertexStar (K : Set (Finset J)) (j : J) : Set (actualSpinBarycentricUnderlying K) :=
  ⋃ s : {s : Finset J // s ∈ K ∧ j ∈ s}, actualSpinPhysicalClosedCell K s.val

theorem actual_spin_an_actual_closed_native_vertex_star_is_closed_and_contains_its_whole_genuine_open_star
    (K : Set (Finset J)) (e : B ≃ₜ actualSpinBarycentricUnderlying K) (j : J) :
    IsClosed (e ⁻¹' actualSpinClosedGeometricVertexStar K j) ∧
      actualSpinPhysicalOpenStar K e {j} ⊆ e ⁻¹' actualSpinClosedGeometricVertexStar K j := by
  classical
  have cl : IsClosed (actualSpinClosedGeometricVertexStar K j) := by
    apply isClosed_iUnion_of_finite
    intro s
    exact (actual_spin_the_real_closed_cell_is_closed_preconnected_and_contains_its_own_original_barycenter
      K s.val s.property.1 ⟨j,s.property.2⟩).1
  refine ⟨cl.preimage e.continuous,?_⟩
  intro x hx
  obtain ⟨s,ks,xs⟩ := (e x).property
  have ps : 0<(e x).val j := hx j (Finset.mem_singleton_self j)
  have js : j∈s := by
    by_contra h
    exact ps.ne' (xs.2.2 j h)
  exact mem_iUnion.mpr ⟨⟨s,ks,js⟩,xs⟩

theorem actual_spin_realization_preserving_each_true_closed_cell_transports_its_closed_stars_to_exactly_its_true_cocell_unions
    (K : Set (Finset J)) (e : B ≃ₜ actualSpinBarycentricUnderlying K) (F : E ≃ₜ actualSpinBarycentricUnderlying K)
    (cell : Finset J → Set E) (read : ∀ s ∈ K, ∀ x, x∈cell s ↔ F x∈actualSpinPhysicalClosedCell K s)
    (j : J) :
    e ⁻¹' actualSpinClosedGeometricVertexStar K j = (F.symm ∘ e) ⁻¹' ⋃ s : {s : Finset J // s ∈ K ∧ j∈s}, cell s.val := by
  ext x
  change (e x ∈ ⋃ s : {s : Finset J // s ∈ K ∧ j∈s}, actualSpinPhysicalClosedCell K s.val) ↔
    F.symm (e x) ∈ ⋃ s : {s : Finset J // s ∈ K ∧ j∈s}, cell s.val
  simp only [mem_iUnion]
  constructor
  · rintro ⟨s,h⟩
    refine ⟨s,(read s.val s.property.1 _).mpr ?_⟩
    rwa [F.apply_symm_apply]
  · rintro ⟨s,h⟩
    refine ⟨s,?_⟩
    have q := (read s.val s.property.1 _).mp h
    rwa [F.apply_symm_apply] at q

#print axioms actual_spin_an_actual_closed_native_vertex_star_is_closed_and_contains_its_whole_genuine_open_star
#print axioms actual_spin_realization_preserving_each_true_closed_cell_transports_its_closed_stars_to_exactly_its_true_cocell_unions
end
end EMClassification.Tod3.SpinObstruction
