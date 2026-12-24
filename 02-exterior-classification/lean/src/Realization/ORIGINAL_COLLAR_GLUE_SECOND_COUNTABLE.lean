import TOD2_REALIZATION_ORIGINAL_OPEN_COLLAR_GLUING_TOPOLOGY_R6
import Mathlib.Topology.Bases

/-! The actual glue uses the open quotient chart topology, so a
finite/countable family of actual regular collars preserves second
countability. It does not follow merely from being a continuous image. -/
namespace EMClassification.ConverseGlue
open Set Function Topology
noncomputable section
set_option autoImplicit false
variable {X I : Type*} {C:I→Type*} [TopologicalSpace X]
variable [∀i,TopologicalSpace (C i)]

theorem original_glue_actual_producer_open
    (e : ∀i,OpenPartialHomeomorph (C i) X) : IsOpenMap (producer e) := by
  intro U Ou
  let L : Set X := Sum.inl ⁻¹' U
  let R (i:I) : Set (C i) := (fun c:C i=>Sum.inr ⟨i,c⟩) ⁻¹' U
  have Lo : IsOpen L := Ou.preimage continuous_inl
  have Ro (i:I) : IsOpen (R i) := Ou.preimage (continuous_inr.comp continuous_sigmaMk)
  have E : producer e '' U=exteriorIncl e '' L ∪ ⋃ i,collarIncl e i '' R i := by
    ext w
    constructor
    · rintro ⟨(x|⟨i,c⟩),h,rfl⟩
      · exact Or.inl ⟨x,h,rfl⟩
      · exact Or.inr (mem_iUnion.2 ⟨i,c,h,rfl⟩)
    · rintro (⟨x,h,rfl⟩|Q)
      · exact ⟨Sum.inl x,h,rfl⟩
      · obtain ⟨i,c,h,rfl⟩ := mem_iUnion.1 Q
        exact ⟨Sum.inr ⟨i,c⟩,h,rfl⟩
  rw [E]
  exact (exteriorIncl_isOpen e L Lo).union (isOpen_iUnion fun i=>collarIncl_isOpen e i _ (Ro i))

theorem original_glue_actual_second_countable
    [Countable I] [SecondCountableTopology X] [∀i,SecondCountableTopology (C i)]
    (e : ∀i,OpenPartialHomeomorph (C i) X) : SecondCountableTopology (Space e) := by
  have C0 : Continuous (producer e) := by
    apply continuous_def.mpr
    intro U hU
    exact hU
  exact IsOpenQuotientMap.secondCountableTopology
    ⟨producer_surjective e,C0,original_glue_actual_producer_open e⟩

end
end EMClassification.ConverseGlue
#print axioms EMClassification.ConverseGlue.original_glue_actual_producer_open
#print axioms EMClassification.ConverseGlue.original_glue_actual_second_countable
