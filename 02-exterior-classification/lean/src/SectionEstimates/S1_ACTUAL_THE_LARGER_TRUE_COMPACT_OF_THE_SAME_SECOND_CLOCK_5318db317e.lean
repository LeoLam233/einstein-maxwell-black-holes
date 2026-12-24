import TOD4_TOD5_S1_ACTUAL_A_TRUE_CLOCK_OPEN_GERM_ON_THE_SMALL_RIM_EXTENDS_TO_A_COMPACT_COLLAR_OF_THE_SAME_WEAK_GRAPH
namespace EMClassification.Tod4
open Set Filter Function Topology
open scoped Topology
noncomputable section

set_option maxHeartbeats 6500000 in
/-- Keep the original visible screen and the real clock. A
smaller compact collar of the exact same first graph can be
chosen inside its larger compact collar, with all closed
visible contacts in the already given second-clock domain.
Compactness of the larger core suffices; in particular this
does not ask for a new global chart on invisible labels. -/
theorem actualS1_a_genuine_larger_compact_core_pays_a_further_collar_on_which_the_same_second_clock_is_defined
    {X Y : Type*} [TopologicalSpace X] [T2Space X] [TopologicalSpace Y]
    (D W L B : Set X) (LC : IsCompact L) (BC : IsCompact B)
    (LB : L⊆interior B) (BW : B⊆W)
    (Γ : (W∩closure D : Set X)→Y) (ΓC : Continuous Γ)
    (A : Set Y) (AO : IsOpen A)
    (old : ∀ q : (W∩closure D : Set X),q.val∈L→Γ q∈A) :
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
  let j : B→X := Subtype.val
  let L₀ := j ⁻¹' L
  let V₀ := j ⁻¹' V
  let _ : CompactSpace B := isCompact_iff_compactSpace.mp BC
  have jL : j '' L₀=L := by
    ext y
    constructor
    · rintro ⟨z,Z,rfl⟩; exact Z
    · intro Y
      exact ⟨⟨y,interior_subset (LB Y)⟩,Y,rfl⟩
  have L₀C : IsCompact L₀ := (Subtype.isCompact_iff).mpr (jL.symm ▸ LC)
  obtain ⟨K,KC,_,Kint,KV⟩ := exists_compact_closed_between L₀C
    (VO.preimage continuous_subtype_val) (fun _ Z=>LV Z)
  let K' := j '' K
  have K'V : K'⊆V := by rintro _ ⟨z,Z,rfl⟩; exact KV Z
  have KI : L⊆interior K' := by
    intro y Y
    let b : B := ⟨y,interior_subset (LB Y)⟩
    have BI : b∈interior K := Kint Y
    obtain ⟨U,UO,UR⟩ := Topology.IsEmbedding.subtypeVal.isInducing.isOpen_iff.mp (isOpen_interior : IsOpen (interior K))
    have YU : y∈U := by
      change b∈(Subtype.val : B→X) ⁻¹' U
      rw [UR]
      exact BI
    apply mem_interior_iff_mem_nhds.mpr
    apply Filter.mem_of_superset ((UO.inter isOpen_interior).mem_nhds ⟨YU,LB Y⟩)
    intro z Z
    let t : B := ⟨z,interior_subset Z.2⟩
    have tU : t∈(Subtype.val : B→X) ⁻¹' U := Z.1
    rw [UR] at tU
    exact ⟨t,interior_subset tU,rfl⟩
  refine ⟨K',KC.image continuous_subtype_val,KI,fun _ Q=>(K'V Q).2,?_⟩
  intro q Q
  rcases (K'V Q).1 with H|H
  · exact (read q).mp H
  · exact (H q.property.2).elim
end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_a_genuine_larger_compact_core_pays_a_further_collar_on_which_the_same_second_clock_is_defined
