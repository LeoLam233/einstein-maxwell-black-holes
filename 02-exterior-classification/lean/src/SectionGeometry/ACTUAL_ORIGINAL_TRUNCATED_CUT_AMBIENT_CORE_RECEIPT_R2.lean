import TOD6_OTHER_END_ACTUAL_TRUNCATED_SEPARATED_CUT_COMPACT_FROM_FINITE_CORE
import TOD4_S1_ACTUAL_OLD_CUT_TRUE_COMPACT_NEIGHBORHOOD_WITHIN_OPEN_R3

open Set Filter Function
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

def ClassificationInput.actualS1SameTruncatedOldCutAmbientClosure
    (H : ClassificationInput (M:=M) (S:=S)) (x₀ : H.outside) (R : ℝ) : Set M :=
  closure {x : M | (∃ p∈H.cutComponent x₀,p.val=x) ∧ x∉endTail H.selectedEnd.ι R}

/-- The projection of the same truncated old cut is compact and
closes on the same physical cut and the same original outer
domain. The only macroscopic hypotheses are the original finite
core and the actual nonselected-end exclusions. -/
theorem ClassificationInput.actualS1_same_truncated_original_cut_native_compact_from_finite_core
    (H : ClassificationInput (M:=M) (S:=S)) (x₀ : H.outside)
    (i : Fin H.endCount) (R : ℝ) (b : Fin H.endCount→ℝ)
    (K : Set M) (hK : IsCompact K)
    (hCover : closure (range H.cut.inclusion) ⊆ K ∪ ⋃ j,endTail (H.finiteEnds j).ι (b j))
    (hi : endTail (H.finiteEnds i).ι (b i)⊆endTail H.selectedEnd.ι R)
    (hNo : ∀ j,j≠i→∀ x∈endTail (H.finiteEnds j).ι (b j),∀ p∈H.cutComponent x₀,p.val≠x) :
    let J := H.actualS1SameTruncatedOldCutAmbientClosure x₀ R
    IsCompact J ∧ J⊆closure (range H.cut.inclusion) ∧ J⊆closure H.outside := by
  let _ := H.hausdorff
  intro J
  let X := {x : M | (∃ p∈H.cutComponent x₀,p.val=x) ∧ x∉endTail H.selectedEnd.ι R}
  have C : X⊆range H.cut.inclusion := by
    rintro x ⟨⟨p,P,rfl⟩,_⟩
    have Q : p∈H.cutInExterior := connectedComponentIn_subset _ _ P
    exact Q
  have D : X⊆H.outside := by
    rintro x ⟨⟨p,_,rfl⟩,_⟩
    exact p.property
  have E : X⊆K := by
    intro x Xmem
    rcases hCover (subset_closure (C Xmem)) with xK|xEnd
    · exact xK
    · obtain ⟨j,J⟩ := mem_iUnion.mp xEnd
      obtain ⟨⟨p,P,hp⟩,hx⟩ := Xmem
      by_cases e : j=i
      · exact (hx (hi (e ▸ J))).elim
      · exact (hNo j e x J p P hp).elim
  exact ⟨hK.of_isClosed_subset isClosed_closure (closure_minimal E hK.isClosed),closure_mono C,closure_mono D⟩

end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualS1_same_truncated_original_cut_native_compact_from_finite_core

