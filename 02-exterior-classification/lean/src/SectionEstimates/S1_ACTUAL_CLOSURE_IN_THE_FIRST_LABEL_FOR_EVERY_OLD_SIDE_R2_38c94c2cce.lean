import TOD4_TOD5_S1_ACTUAL_ORIGINAL_LABELLED_WEAK_SUPPORT_IS_CLOSED_COMPACT_AND_READS_THE_OLD_CUT_R2
import TOD4_TOD5_S1_ACTUAL_THE_FIRST_RAW_TEMPORAL_THICKENING_KEEPS_ITS_EXACT_ORIGINAL_LABELLED_OPEN_EXTERIOR_WITH_THE_SAME_WIDTH_R2

open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

/-- Closure of an actual old-side stratum of the first open
copied DOC lifts to closure in the original separated topology.
The lift is to its own original label, including at a doubly
labelled event. The true copied exterior alone need not be
closed in the larger native thickening. -/
theorem ClassificationInput.actualS1_first_copied_DOC_transfers_every_true_old_side_closure_to_its_own_original_label
    (H : ClassificationInput (M:=M) (S:=S)) :
    let L := ActualS1OriginalLabel H
    ∀ (K : Set L) (f : K→M) (_FE : IsClosedEmbedding f)
      (Q : Set M) (π : M→M)
      (_back : ∀ z : K,f z∈Q→π (f z)=z.val.point)
      (C : Set H.outside),
      let D₀ := Q∩f '' (Subtype.val ⁻¹' (interior K∩{z : L|z.point∈H.outside}))
      let A := D₀∩π ⁻¹' ((Subtype.val : H.outside→M) '' C)
      closure A ⊆ f '' (Subtype.val ⁻¹' closure (actualS1OriginalInteriorLabels H C)) := by
  intro L K f FE Q π back C D₀ A
  apply closure_minimal
  · rintro z ⟨⟨Z,⟨x,X,E⟩⟩,W⟩
    have XQ : f x∈Q := E.symm ▸ Z
    refine ⟨x,subset_closure ?_,E⟩
    change x.val.point∈(Subtype.val : H.outside→M) '' C
    rw [←back x XQ,E]
    exact W
  · exact FE.isClosedMap _ (isClosed_closure.preimage continuous_subtype_val)

/-- A smaller open buffer around each genuine retained label
has its whole original-carrier preimage inside the interior of
the first carrier. Closures computed there never land on its
artificial outer boundary. -/
theorem actualS1_closed_original_label_carrier_has_an_open_native_interior_buffer_at_each_retained_label
    {L X : Type*} [TopologicalSpace L] [TopologicalSpace X]
    (K : Set L) (f : K→X) (FE : IsClosedEmbedding f)
    (k : K) (h : k.val∈interior K) :
    ∃ U : Set X,IsOpen U∧f k∈U∧∀ x : K,f x∈U→x.val∈interior K := by
  let C : Set K := Subtype.val ⁻¹' (interior K)ᶜ
  have CC : IsClosed C := isOpen_interior.isClosed_compl.preimage continuous_subtype_val
  let U := (f '' C)ᶜ
  have O : IsOpen U := (FE.isClosedMap C CC).isOpen_compl
  have K' : f k∈U := by
    rintro ⟨l,L,E⟩
    exact L ((FE.isEmbedding.injective E).symm ▸ h)
  refine ⟨U,O,K',?_⟩
  intro x X
  by_contra B
  exact X ⟨x,B,rfl⟩

end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualS1_first_copied_DOC_transfers_every_true_old_side_closure_to_its_own_original_label
#print axioms EMClassification.actualS1_closed_original_label_carrier_has_an_open_native_interior_buffer_at_each_retained_label

