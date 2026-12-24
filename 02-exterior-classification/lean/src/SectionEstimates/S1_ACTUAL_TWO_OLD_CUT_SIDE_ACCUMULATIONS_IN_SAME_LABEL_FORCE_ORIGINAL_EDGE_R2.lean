import TOD4_TOD5_S1_ACTUAL_TRUE_LABEL_GERM_SELECTS_CONNECTED_CUT_FREE_PATCH_FOR_BOTH_RIM_READS_R2

open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

/-- If the two old open cut sides accumulate in one and the
same original exterior label germ, the point is in the closure
of the original cut. Mixing two labels at the projected point
would not imply this conclusion. -/
theorem ClassificationInput.actualS1_same_original_corner_true_both_side_accumulations_force_old_cut_closure
    (H : ClassificationInput (M:=M) (S:=S)) (a : H.outside) (P : ActualS1RetainedOriginalSides H a)
    (l : OriginalExteriorSideGerm (originalExteriorSideLabels H.outside))
    (hP : ∃ᶠ x in l.germ,x∈(Subtype.val : H.outside→M) '' P.past)
    (hF : ∃ᶠ x in l.germ,x∈(Subtype.val : H.outside→M) '' P.future) :
    l.point∈closure ((Subtype.val : H.outside→M) '' H.cutComponent a) := by
  by_contra N
  obtain ⟨V,C,D,Vg⟩ := H.actualS1_same_original_label_germ_supplies_connected_cut_free_exterior_room a l N
  have K : V⊆P.past∪P.future := by
    intro x X
    have E : x∈P.past∪P.future∪H.cutComponent a := by rw [P.cover]; exact mem_univ _
    exact E.elim id (fun Y=>(Set.disjoint_left.mp D X Y).elim)
  have vp : (V∩P.past).Nonempty := by
    obtain ⟨x,⟨xP,XP,eP⟩,⟨xV,XV,eV⟩⟩ := (hP.and_eventually Vg).exists
    have eq : xV=xP := Subtype.ext (eV.trans eP.symm)
    exact ⟨xV,XV,eq.symm ▸ XP⟩
  have vf : (V∩P.future).Nonempty := by
    obtain ⟨x,⟨xF,XF,eF⟩,⟨xV,XV,eV⟩⟩ := (hF.and_eventually Vg).exists
    have eq : xV=xF := Subtype.ext (eV.trans eF.symm)
    exact ⟨xV,XV,eq.symm ▸ XF⟩
  obtain ⟨x,_,A,B⟩ := C P.past P.future P.past_open P.future_open K vp vf
  exact Set.disjoint_left.mp P.disjoint A B

end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualS1_same_original_corner_true_both_side_accumulations_force_old_cut_closure
