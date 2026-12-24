import TOD2_REALIZATION_ORIGINAL_OPEN_COLLAR_GLUING_SET_R5
import Mathlib.Topology.Constructions
import Mathlib.Topology.Constructions.SumProd

namespace EMClassification.ConverseGlue
open Set Function Topology
open scoped Topology
noncomputable section
set_option autoImplicit false
variable {X I : Type*} {C:I→Type*} [TopologicalSpace X]
variable [∀i,TopologicalSpace (C i)]

instance collarTopology (e : ∀i,OpenPartialHomeomorph (C i) X) :
    TopologicalSpace (Space e) :=
  TopologicalSpace.coinduced (producer e) inferInstance

theorem collarGluing_isOpen_iff (e : ∀i,OpenPartialHomeomorph (C i) X) (U:Set (Space e)) :
    IsOpen U ↔ IsOpen (exteriorIncl e ⁻¹' U) ∧ ∀i, IsOpen (collarIncl e i ⁻¹' U) := by
  change (IsOpen (exteriorIncl e ⁻¹' U) ∧
    IsOpen ((fun s : Σ i,C i=>collarIncl e s.1 s.2) ⁻¹' U)) ↔ _
  exact and_congr_right' isOpen_sigma_iff

theorem exteriorIncl_isOpen (e : ∀i,OpenPartialHomeomorph (C i) X) :
    IsOpenMap (exteriorIncl e) := by
  intro U hU
  refine (collarGluing_isOpen_iff e _).2 ⟨?_,fun i=>?_⟩
  · rwa [preimage_image_eq _ (exteriorIncl_injective e)]
  · rw [collar_preimage_exterior]
    exact (e i).isOpen_inter_preimage hU

theorem collarIncl_isOpen (e : ∀i,OpenPartialHomeomorph (C i) X) (j:I) :
    IsOpenMap (collarIncl e j) := by
  intro V hV
  refine (collarGluing_isOpen_iff e _).2 ⟨?_,fun i=>?_⟩
  · rw [exterior_preimage_collar]
    exact (e j).isOpen_image_source_inter hV
  · by_cases h:i=j
    · subst i
      rwa [preimage_image_eq _ (collarIncl_injective e j)]
    · rw [collar_preimage_other_collar e i j h]
      exact (e i).isOpen_inter_preimage ((e j).isOpen_image_source_inter hV)

theorem original_exterior_openEmbedding (e : ∀i,OpenPartialHomeomorph (C i) X) :
    IsOpenEmbedding (exteriorIncl e) := by
  apply IsOpenEmbedding.of_continuous_injective_isOpenMap
  · exact continuous_def.mpr fun U hU=>((collarGluing_isOpen_iff e U).1 hU).1
  · exact exteriorIncl_injective e
  · exact exteriorIncl_isOpen e

theorem original_collar_openEmbedding (e : ∀i,OpenPartialHomeomorph (C i) X) (j:I) :
    IsOpenEmbedding (collarIncl e j) := by
  apply IsOpenEmbedding.of_continuous_injective_isOpenMap
  · exact continuous_def.mpr fun U hU=>((collarGluing_isOpen_iff e U).1 hU).2 j
  · exact collarIncl_injective e j
  · exact collarIncl_isOpen e j

end
end EMClassification.ConverseGlue
#print axioms EMClassification.ConverseGlue.collarGluing_isOpen_iff
#print axioms EMClassification.ConverseGlue.original_exterior_openEmbedding
#print axioms EMClassification.ConverseGlue.original_collar_openEmbedding
