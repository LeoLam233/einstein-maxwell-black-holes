import TOD4_TOD5_S1_ACTUAL_THE_HONEST_INVERSE_CATALOGUE_OF_THE_SAME_GAMMA_PAYS_A_FINITE_SMOOTH_PARTITION_WITH_ITS_TRUE_WRITERS
import TOD4_TOD5_S1_ACTUAL_THE_TRUE_REFINED_TRANSVERSE_PARTITION_HAS_GLOBALLY_COMPACT_CLOSED_ACTIVE_SUPPORTS
namespace EMClassification
open Set Filter Function Topology Tod4
open scoped Topology Manifold ContDiff BigOperators
noncomputable section

set_option maxHeartbeats 11000000 in
/-- Subordinate the actual partition *after* shrinking the
honest short-flow writers. The compact set can be a proper
closed subset of the previously constructed base. The
chosen receipt, including radii and genuinely inward samples,
is kept at its original center and sharp local refinement;
only the weights depend on the new finite subcover. -/
theorem actualS1_true_compact_short_span_refines_the_partition_after_its_own_open_receiving_rooms
    {X Q I : Type*} [TopologicalSpace X] [SecondCountableTopology X]
    [TopologicalSpace Q] [T2Space Q]
    (p : X→Q) (pO : IsOpenQuotientMap p)
    (e : I→OpenPartialHomeomorph Q SpaceModel)
    (trans : ∀ i j,ContDiffOn ℝ ∞ ((e i).symm.trans (e j)) ((e i).symm.trans (e j)).source)
    (K : Set Q) (KC : IsCompact K) (KN : K.Nonempty)
    (P : K→I→Set Q→Prop)
    (loc : ∀ q : K,∃ (i : I) (V : Set Q),IsOpen V∧q.val∈V∧V⊆(e i).source∧P q i V) :
    ∃ O : Set Q,IsOpen O ∧
      ∃ L : Set O,IsCompact L∧(Subtype.val : O→Q) '' L=K ∧
      ∃ A : ChartedSpace SpaceModel O,letI := A
        IsManifold CutModel ∞ O ∧
        ∃ (F : Finset L) (N : Set O) (χ : L→O→ℝ),IsOpen N∧L⊆N∧
          (∀ z∈N,(∀ i∈F,0≤χ i z)∧∑ i∈F,χ i z=1)∧
          ∀ i∈F,ContMDiffOn CutModel RModel ∞ (χ i) N∧HasCompactSupport (χ i)∧
            ∃ (j : I) (f : OpenPartialHomeomorph O SpaceModel) (V : Set Q),
              IsOpen V∧i.val.val∈V∧V⊆(e j).source∧f∈A.atlas∧
              f.source=Subtype.val ⁻¹' (e j).source∧ (∀ z : O,f z=e j z.val)∧
              tsupport (χ i)⊆Subtype.val ⁻¹' V ∧
              ∃ q : K,q.val=i.val.val∧P q j V := by
  classical
  choose j V Vo Vc VS receipt using loc
  let O : Set Q := ⋃ i,(e i).source
  have KO : K⊆O := fun x X=>mem_iUnion.mpr ⟨j ⟨x,X⟩,VS ⟨x,X⟩ (Vc ⟨x,X⟩)⟩
  obtain ⟨x,X⟩ := KN
  obtain ⟨f,Oo,SC,R,A,AM,_,AT⟩ :=
    actualS1_the_true_open_short_span_has_a_smooth_manifold_structure_with_exactly_its_original_physical_atlas
      p pO e O rfl ⟨x,KO X⟩ trans
  let _ : SecondCountableTopology O := SC
  let _ : ChartedSpace SpaceModel O := A
  let _ : IsManifold CutModel ∞ O := AM
  let L : Set O := (Subtype.val : O→Q) ⁻¹' K
  have LK : (Subtype.val : O→Q) '' L=K := by
    ext z
    constructor
    · rintro ⟨z,Z,rfl⟩; exact Z
    · intro Z; exact ⟨⟨z,KO Z⟩,Z,rfl⟩
  have LC : IsCompact L := by rw [Subtype.isCompact_iff,LK]; exact KC
  let η : L→K := fun k=>⟨k.val.val,k.property⟩
  let Z : L→Set O := fun k=>(Subtype.val : O→Q) ⁻¹' V (η k)
  have Zo (k : L) : IsOpen (Z k) := (Vo (η k)).preimage continuous_subtype_val
  have mem (k : L) : k.val∈Z k := Vc (η k)
  obtain ⟨F,N,χ,No,LN,props,norm⟩ :=
    actualS1_true_compact_transverse_base_constructs_one_finite_smooth_partition_of_compact_closed_supports L LC Z Zo mem
  refine ⟨O,Oo,L,LC,LK,A,AM,F,N,χ,No,LN,norm,?_⟩
  intro k kF
  let q := η k
  have atF : f (j q)∈A.atlas := AT.symm ▸ mem_range_self (j q)
  exact ⟨(props k kF).1,(props k kF).2.2,j q,f (j q),V q,Vo q,Vc q,VS q,atF,(R (j q)).1,(R (j q)).2,
    (props k kF).2.1,q,rfl,receipt q⟩

end
end EMClassification
#print axioms EMClassification.actualS1_true_compact_short_span_refines_the_partition_after_its_own_open_receiving_rooms
