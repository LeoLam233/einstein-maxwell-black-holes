import TOD4_TOD5_S1_ACTUAL_ORIGINAL_LABELLED_WEAK_SUPPORT_IS_CLOSED_COMPACT_AND_READS_THE_OLD_CUT_R2
import TOD4_TOD5_S1_ACTUAL_DISTINGUISHED_NEW_CUT_COMPONENT_KEEPS_EVERY_WHOLE_CONNECTED_ORIGINAL_GRAPH_GERM_AT_ITS_FINITE_EDGE_R3

namespace EMClassification.Tod4
open Set Filter Function Topology
open scoped Topology Manifold ContDiff
noncomputable section

variable {M S : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
  [MeasurableSpace M] [BorelSpace M]

set_option maxHeartbeats 6100000 in
/-- Choose the actual component containing the retained
original tail. Its truncated separated closure is compact:
new points are in the same compact true smoothing band,
old points in the original truncated compact core.
Properness of the actual separated projection transfers
compactness without choosing boundary labels or identifying
two different ones above one ambient event. -/
theorem _root_.EMClassification.ClassificationInput.actualS1_the_actual_distinguished_acausal_component_has_its_original_tail_and_compact_truncated_labelled_closure
    (H : ClassificationInput (M:=M) (S:=S))
    (G W Old Tail : Set H.outside) (gC : IsClosed G) (p : H.outside) (pT : p∈Tail)
    (tail_connected : IsPreconnected Tail) (tail : Tail⊆G)
    (keep : G⊆W∪Old)
    (acausal : ∀ x y : H.outside,x∈G→y∈G→CausalIn H.g H.timeDirection H.outside x y→x=y)
    (L K : Set M) (LC : IsCompact L) (KC : IsCompact K)
    (newBound : ∀ x∈W,x.val∈L) (oldBound : ∀ x∈Old \ Tail,x.val∈K) :
    let S₁ := connectedComponentIn G p
    IsClosed S₁ ∧ Tail⊆S₁ ∧
    (∀ x y : H.outside,x∈S₁→y∈S₁→CausalIn H.g H.timeDirection H.outside x y→x=y)∧
    IsCompact (closure (actualS1OriginalInteriorLabels H (S₁ \ Tail))) := by
  intro S₁
  have sub : S₁⊆G := connectedComponentIn_subset G p
  have pS : p∈S₁ := mem_connectedComponentIn (tail pT)
  have SC : IsClosed S₁ := isClosed_of_closure_subset
    (isPreconnected_connectedComponentIn.closure.subset_connectedComponentIn
      (subset_closure pS) (closure_minimal sub gC))
  have ST : Tail⊆S₁ := tail_connected.subset_connectedComponentIn pT tail
  let V := closure H.outside
  let R := L∪K
  let A : Set V := (Subtype.val : V→M) ⁻¹' R
  have RC : IsCompact R := LC.union KC
  have EA : (Subtype.val : V→M) '' A=R∩V := by
    ext x
    constructor
    · rintro ⟨v,Y,rfl⟩
      exact ⟨Y,v.property⟩
    · intro X
      exact ⟨⟨x,X.2⟩,X.1,rfl⟩
  have AC : IsCompact A := Subtype.isCompact_iff.mpr (EA.symm ▸ RC.inter_right isClosed_closure)
  let q := originalActualExteriorSeparatedProjection H.outside
  have Bc : IsCompact (q ⁻¹' A) := H.original_exterior_actual_separated_projection_compact_preimage A AC
  have Bclosed : IsClosed (q ⁻¹' A) := by
    change IsClosed (OriginalExteriorSideGerm.point ⁻¹' R)
    exact RC.isClosed.preimage OriginalExteriorSideGerm.point_continuous
  have labels : actualS1OriginalInteriorLabels H (S₁ \ Tail)⊆q ⁻¹' A := by
    rintro l ⟨x,X,e⟩
    change l.point∈L∪K
    rw [←e]
    rcases keep (sub X.1) with W'|O'
    · exact Or.inl (newBound x W')
    · exact Or.inr (oldBound x ⟨O',X.2⟩)
  exact ⟨SC,ST,fun x y X Y=>acausal x y (sub X) (sub Y),
    Bc.of_isClosed_subset isClosed_closure (closure_minimal labels Bclosed)⟩

end
end EMClassification.Tod4
#print axioms EMClassification.ClassificationInput.actualS1_the_actual_distinguished_acausal_component_has_its_original_tail_and_compact_truncated_labelled_closure
