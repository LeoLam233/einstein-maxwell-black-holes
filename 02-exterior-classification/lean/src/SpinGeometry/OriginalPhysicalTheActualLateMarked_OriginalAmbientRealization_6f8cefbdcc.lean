import C30RSeatSpin.OriginalClosedPhysicalAFDecompositionExactlyPaysItsCofinalCore
import CLASSIFICATION_TARGET_G_R2

/-! Retaining the compact cut on the actual witness of either reverse
model. The cover must hold at a radius strictly inside each already
registered AF coordinate domain. The compact set and the tails are
all subsets of the same old ambient closure. -/
namespace EMClassification
open Set Function
open scoped Topology ContDiff Manifold
noncomputable section
set_option autoImplicit false

theorem ClassificationInput.the_actual_late_open_marked_cover_produces_the_cofinal_compact_core_of_its_same_original_cut
    {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
    [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
    [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
    (H : ClassificationInput (M:=M) (S:=S)) (r : Fin H.endCount→ℝ)
    (left : ∀i,(H.finiteEnds i).R₀<r i)
    (K : Set M) (compact : IsCompact K)
    (cover : closure (range H.cut.inclusion)=K∪⋃i,endTail (H.finiteEnds i).ι (r i)) :
    H.OriginalMarkedCofinalCore := by
  apply (H.the_same_compact_part_and_original_closed_AF_charts_are_equivalent_to_the_original_cofinal_compact_core).1
  refine ⟨r,K,left,compact,subset_antisymm ?_ ?_⟩
  · intro z hz
    rw [cover] at hz
    rcases hz with ink|ht
    · exact Or.inl ink
    · obtain ⟨i,x,hx,p⟩ := mem_iUnion.mp ht
      exact Or.inr (mem_iUnion.mpr ⟨i,x,(show r i<‖x‖ from hx).le,p⟩)
  · intro z hz
    rcases hz with ink|ht
    · rw [cover]
      exact Or.inl ink
    · obtain ⟨i,x,hx,p⟩ := mem_iUnion.mp ht
      have far : (H.finiteEnds i).R₀<‖x‖ := (left i).trans_le hx
      exact subset_closure ⟨(H.finiteEnds i).cutChart x,((H.finiteEnds i).sameCut far).symm.trans p⟩

def AmbientRealization.hasLiteralC30ROriginalCompactCut (A : AmbientRealization) : Prop :=
  letI := A.ambientTopology
  letI := A.cutTopology
  letI := A.ambientCharts
  letI := A.cutCharts
  letI := A.ambientManifold
  letI := A.cutManifold
  A.data.OriginalMarkedCofinalCore

#print axioms ClassificationInput.the_actual_late_open_marked_cover_produces_the_cofinal_compact_core_of_its_same_original_cut
end
end EMClassification
