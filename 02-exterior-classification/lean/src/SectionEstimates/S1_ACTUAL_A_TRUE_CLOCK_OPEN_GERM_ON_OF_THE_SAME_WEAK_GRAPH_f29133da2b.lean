import TOD4_TOD5_S1_ACTUAL_TWO_NESTED_COMPACT_TRANSVERSE_CORES_EXIST_INSIDE_ANY_OPEN_PART_OF_THE_TRUE_CHART_SPAN
namespace EMClassification.Tod4
open Set Function Filter Topology
open scoped Topology
noncomputable section

/-- Keep the same old graph and shrink only its already given
larger compact collar. After choosing a new clock on the small
closed section, every closed visible contact over the shrunk
collar lies within that clock's own domain. No extension over the
collapsed outside base is needed. -/
theorem actualS1_a_true_open_clock_germ_over_the_smaller_native_core_pays_a_same_graph_collar_with_the_same_clock_domain
    {X Y I : Type*} [TopologicalSpace X] [T2Space X] [TopologicalSpace Y]
    (e : I→OpenPartialHomeomorph X SpaceModel)
    (D W L B : Set X) (LC : IsCompact L) (LN : L.Nonempty)
    (LB : L⊆interior B) (BW : B⊆W)
    (Γ : (W∩closure D : Set X)→Y) (ΓC : Continuous Γ)
    (A : Set Y) (AO : IsOpen A)
    (old : ∀ q : (W∩closure D : Set X),q.val∈L→Γ q∈A)
    (charts : L⊆⋃ i,(e i).source) :
    ∃ L' : Set X,IsCompact L'∧L⊆interior L'∧L'⊆interior B ∧
      ∀ q : (W∩closure D : Set X),q.val∈L'→Γ q∈A := by
  let Z : Set (W∩closure D : Set X) := Γ ⁻¹' A
  have ZO : IsOpen Z := AO.preimage ΓC
  obtain ⟨N,NO,NR⟩ := Topology.IsEmbedding.subtypeVal.isInducing.isOpen_iff.mp ZO
  have read (q : (W∩closure D : Set X)) : q.val∈N↔Γ q∈A := by
    change q∈(Subtype.val : (W∩closure D : Set X)→X) ⁻¹' N↔q∈Z
    rw [←NR]
  let V := (N∪(closure D)ᶜ)∩interior B
  have VO : IsOpen V := (NO.union isClosed_closure.isOpen_compl).inter isOpen_interior
  have LV : L⊆V := by
    intro y Y
    have YB := LB Y
    refine ⟨?_,YB⟩
    by_cases DC : y∈closure D
    · let q : (W∩closure D : Set X) := ⟨y,⟨BW (interior_subset YB),DC⟩⟩
      exact Or.inl ((read q).mpr (old q Y))
    · exact Or.inr DC
  obtain ⟨L',L'',C',_,LL',LL'',cap⟩ :=
    actualS1_two_true_nested_compact_short_cores_inside_any_open_native_buffer e L V LC LN VO LV charts
  have keep : L'⊆V := fun y Y=>cap (interior_subset (LL'' Y))
  refine ⟨L',C',LL',fun _ Y=>(keep Y).2,?_⟩
  intro q Y
  rcases (keep Y).1 with Z'|Z'
  · exact (read q).mp Z'
  · exact (Z' q.property.2).elim

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_a_true_open_clock_germ_over_the_smaller_native_core_pays_a_same_graph_collar_with_the_same_clock_domain
