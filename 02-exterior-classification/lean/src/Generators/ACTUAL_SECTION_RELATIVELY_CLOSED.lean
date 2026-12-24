import DOC_SET_GEOMETRY_R2
import Mathlib.Topology.Connected.Basic

open Set Topology
open scoped Manifold
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
namespace ClassificationInput
variable (H : ClassificationInput (M:=M) (S:=S))

theorem original_cut_in_exterior_isClosed : IsClosed H.cutInExterior := by
  have hs : H.cutInExterior =
        (Subtype.val : H.outside → M) ⁻¹' closure (range H.cut.inclusion) := by
    ext p
    change (p : M) ∈ range H.cut.inclusion ↔ (p : M) ∈ closure (range H.cut.inclusion)
    refine ⟨fun h => subset_closure h, fun h => ?_⟩
    by_contra hn
    exact (Set.disjoint_left.mp H.slice_edge_exterior) ⟨h,hn⟩ p.property
  rw [hs]
  exact isClosed_closure.preimage continuous_subtype_val

def actualExteriorSectionComponent (x : H.cutInExterior) : Set H.outside :=
  Subtype.val '' connectedComponent x

theorem actualExteriorSectionComponent_isClosed (x : H.cutInExterior) :
    IsClosed (H.actualExteriorSectionComponent x) := by
  have he := H.original_cut_in_exterior_isClosed.isClosedEmbedding_subtypeVal
  exact he.isClosedMap _ isClosed_connectedComponent

theorem original_tube_section_preimage_isClosed
    {X : Type*} [TopologicalSpace X] (x : H.cutInExterior)
    (ψ : X → H.outside) (hψ : Continuous ψ) :
    IsClosed (ψ ⁻¹' H.actualExteriorSectionComponent x) :=
  (H.actualExteriorSectionComponent_isClosed x).preimage hψ
end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.original_cut_in_exterior_isClosed
#print axioms EMClassification.ClassificationInput.actualExteriorSectionComponent_isClosed
#print axioms EMClassification.ClassificationInput.original_tube_section_preimage_isClosed