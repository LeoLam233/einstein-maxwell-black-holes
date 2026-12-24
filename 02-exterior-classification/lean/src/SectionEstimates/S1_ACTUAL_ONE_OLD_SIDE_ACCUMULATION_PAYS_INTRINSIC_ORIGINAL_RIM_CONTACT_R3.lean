import TOD4_TOD5_S1_ACTUAL_TWO_OLD_CUT_SIDE_ACCUMULATIONS_IN_SAME_LABEL_FORCE_ORIGINAL_EDGE_R2
import TOD4_TOD5_S1_ACTUAL_LABEL_INTRINSIC_RIM_CONTACTS_READ_ON_SAME_NORMALIZED_WEAK_HEIGHT_R3

open Set Filter Function
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

/-- A single actual old-side approach to an original label is
enough for intrinsic rim contact. If the raw cut is absent
near the point, the entire same germ lies on that side. -/
theorem ClassificationInput.actualS1_frequent_one_old_side_pays_the_same_intrinsic_rim_contact
    (H : ClassificationInput (M:=M) (S:=S)) (a : H.outside) (S0 : ActualS1RetainedOriginalSides H a)
    (l : OriginalExteriorSideGerm (originalExteriorSideLabels H.outside)) :
    ((∃ᶠ x in l.germ,x∈(Subtype.val : H.outside→M) '' S0.past) →
      ActualS1LabelIntrinsicRimContact H a S0.past l) ∧
    ((∃ᶠ x in l.germ,x∈(Subtype.val : H.outside→M) '' S0.future) →
      ActualS1LabelIntrinsicRimContact H a S0.future l) := by
  by_cases z : l.point∈closure ((Subtype.val : H.outside→M) '' H.cutComponent a)
  · exact ⟨fun _=>Or.inl z,fun _=>Or.inl z⟩
  obtain ⟨V,_,D,Vg⟩ := H.actualS1_same_original_label_germ_supplies_connected_cut_free_exterior_room a l z
  have side : ∀ᶠ x in l.germ,x∈(Subtype.val : H.outside→M) '' S0.past ∨
      x∈(Subtype.val : H.outside→M) '' S0.future := by
    filter_upwards [Vg] with x X
    obtain ⟨y,Y,eq⟩ := X
    have C : y∈S0.past∪S0.future∪H.cutComponent a := by rw [S0.cover]; exact mem_univ _
    rcases C with (P|F)|O
    · exact Or.inl ⟨y,P,eq⟩
    · exact Or.inr ⟨y,F,eq⟩
    · exact (Set.disjoint_left.mp D Y O).elim
  have both := H.actualS1_same_original_corner_true_both_side_accumulations_force_old_cut_closure a S0 l
  constructor
  · intro P
    apply Or.inr
    by_contra n
    have np : ∃ᶠ x in l.germ,x∉(Subtype.val : H.outside→M) '' S0.past := by
      simpa only [Filter.Frequently,not_not] using n
    exact z (both P ((np.and_eventually side).mono (fun _ X=>X.2.resolve_left X.1)))
  · intro F
    apply Or.inr
    by_contra n
    have nf : ∃ᶠ x in l.germ,x∉(Subtype.val : H.outside→M) '' S0.future := by
      simpa only [Filter.Frequently,not_not] using n
    exact z (both ((nf.and_eventually side).mono (fun _ X=>X.2.resolve_right X.1)) F)

end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualS1_frequent_one_old_side_pays_the_same_intrinsic_rim_contact
