import TOD4_TOD5_S1_ACTUAL_NORMALIZED_WEAK_GRAPH_READS_SAME_ORIGINAL_CUT_CLOSURE_FACE_CONTACT
import TOD6_HORIZON_ACTUAL_SEPARATED_PHYSICAL_EXTERIOR_BRANCH_PAIR

open Set Filter Function Metric
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

/-- Intrinsic old weak-graph contact on the selected labels:
the old cut accumulates at the event or the original open
interior side occupies that same retained neighbourhood germ.
Neither case refers to a preferred coordinate vertical. -/
def ActualS1LabelIntrinsicRimContact
    (H : ClassificationInput (M:=M) (S:=S)) (a : H.outside)
    (P : Set H.outside) (l : OriginalExteriorSideGerm (originalExteriorSideLabels H.outside)) : Prop :=
  l.point∈closure ((Subtype.val : H.outside→M) '' H.cutComponent a) ∨
    ∀ᶠ q in l.germ,q∈(Subtype.val : H.outside→M) '' P

namespace ActualS1OriginalNormalizedCornerWeakRoom
variable {H : ClassificationInput (M:=M) (S:=S)} {a : H.outside} {p : M}

set_option maxHeartbeats 2100000 in
/-- The intrinsic upper and lower contact predicates produce
literal height equalities in the same true normalized room.
At the old physical cut closure this is the chronological
argument; elsewhere it uses the actual label germ of the
physical vertical, not only its ambient endpoint. -/
theorem actualS1_same_normalized_weak_graph_reads_both_intrinsic_original_label_contacts
    (Q : ActualS1OriginalNormalizedCornerWeakRoom H p a)
    (S0 : ActualS1RetainedOriginalSides H a) (x : SpaceModel) (gap : Q.lo x<Q.hi x)
    (ends : (x,Q.lo x)∈Q.U ∧ (x,Q.hi x)∈Q.U) (bounds : Q.lo x≤Q.f x ∧ Q.f x≤Q.hi x)
    (R : ∀ t∈Ioo (Q.lo x) (Q.hi x),∃ b : H.outside,
      b.val=(extChartAt STModel p).symm ((extChartAt STModel p p)+Q.A (t,x)) ∧
      (t<Q.f x→b∈S0.past) ∧ (Q.f x<t→b∈S0.future))
    (lplus lminus : OriginalExteriorSideGerm (originalExteriorSideLabels H.outside)) :
    let e := extChartAt STModel p
    let v := fun t=>e.symm (e p+Q.A (t,x))
    (lplus.point=v (Q.hi x) → Tendsto v (𝓝[<] (Q.hi x)) lplus.germ →
      ActualS1LabelIntrinsicRimContact H a S0.past lplus → Q.f x=Q.hi x) ∧
    (lminus.point=v (Q.lo x) → Tendsto v (𝓝[>] (Q.lo x)) lminus.germ →
      ActualS1LabelIntrinsicRimContact H a S0.future lminus → Q.f x=Q.lo x) := by
  intro e v
  have Z := Q.actualS1_normalized_weak_height_keeps_both_true_closure_face_contacts S0 x gap ends bounds R
  constructor
  · intro L T K
    rcases K with K|K
    · apply Z.1
      change v (Q.hi x)∈closure ((Subtype.val : H.outside→M) '' H.cutComponent a)
      rwa [←L]
    · by_contra F
      have w : Q.f x<Q.hi x := lt_of_le_of_ne bounds.2 F
      have A : ∀ᶠ t in 𝓝[<] (Q.hi x),Q.f x<t :=
        (show ∀ᶠ t in 𝓝 (Q.hi x),Q.f x<t from Ioi_mem_nhds w).filter_mono nhdsWithin_le_nhds
      have B : ∀ᶠ t in 𝓝[<] (Q.hi x),t<Q.hi x := self_mem_nhdsWithin
      obtain ⟨t,⟨b,bP,bV⟩,W,Y⟩ := ((T.eventually K).and (A.and B)).exists
      obtain ⟨c,cV,_,cF⟩ := R t ⟨bounds.1.trans_lt W,Y⟩
      have e : b=c := Subtype.ext (bV.trans cV.symm)
      exact Set.disjoint_left.mp S0.disjoint bP (e.symm ▸ cF W)
  · intro L T K
    rcases K with K|K
    · apply Z.2
      change v (Q.lo x)∈closure ((Subtype.val : H.outside→M) '' H.cutComponent a)
      rwa [←L]
    · by_contra F
      have w : Q.lo x<Q.f x := lt_of_le_of_ne bounds.1 (Ne.symm F)
      have A : ∀ᶠ t in 𝓝[>] (Q.lo x),t<Q.f x :=
        (show ∀ᶠ t in 𝓝 (Q.lo x),t<Q.f x from Iio_mem_nhds w).filter_mono nhdsWithin_le_nhds
      have B : ∀ᶠ t in 𝓝[>] (Q.lo x),Q.lo x<t := self_mem_nhdsWithin
      obtain ⟨t,⟨b,bF,bV⟩,W,Y⟩ := ((T.eventually K).and (A.and B)).exists
      obtain ⟨c,cV,cP,_⟩ := R t ⟨Y,W.trans_le bounds.2⟩
      have e : b=c := Subtype.ext (bV.trans cV.symm)
      exact Set.disjoint_left.mp S0.disjoint (e.symm ▸ cP W) bF

end ActualS1OriginalNormalizedCornerWeakRoom
end
end EMClassification
#print axioms EMClassification.ActualS1OriginalNormalizedCornerWeakRoom.actualS1_same_normalized_weak_graph_reads_both_intrinsic_original_label_contacts
