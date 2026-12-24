import TOD4_TOD5_S1_ACTUAL_EACH_SELECTED_LAMBDA_LABEL_FIXES_ITS_TRUE_ORDINARY_TEMPORAL_CAP_IN_THE_SAME_RETAINED_OLD_SIDE

open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification
open Tod4
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

/-- The weak graph extends the same original labelled cut.
For a genuine vertical through a chosen old label, its actual
physical point fixes both side tests on the one visible interval.
This identifies the canonical height even at an ordinary horizon
contact or a genuinely collapsed corner fibre. -/
theorem ClassificationInput.actualS1_same_old_label_forces_the_original_weak_height_in_its_own_real_tau_fibre
    (H : ClassificationInput (M:=M) (S:=S)) (a : H.cutInExterior)
    (S₀ : ActualS1RetainedOriginalSides H a.val)
    (l : OriginalExteriorSideGerm (originalExteriorSideLabels H.outside))
    (hl : l∈closure (H.otherEndActualSeparatedOriginalCut a.val))
    (c : ℝ→H.outside) (lo hi s t : ℝ)
    (Hs : s∈Icc lo hi) (T : t∈Icc lo hi)
    (down : ∀ u∈Ioo lo hi,u<t→Chronological H.g H.timeDirection (c u).val l.point)
    (up : ∀ u∈Ioo lo hi,t<u→Chronological H.g H.timeDirection l.point (c u).val)
    (oldDown : ∀ u∈Ioo lo hi,u<s→c u∈S₀.past)
    (oldUp : ∀ u∈Ioo lo hi,s<u→c u∈S₀.future) :
    s=t := by
  have label := H.actualS1_true_lower_and_upper_native_temporal_caps_read_the_same_old_sides_at_a_selected_closure_label
    a S₀ l hl
  rcases lt_trichotomy s t with P|P|P
  · obtain ⟨u,L,U⟩ := exists_between P
    have Q : u∈Ioo lo hi := ⟨Hs.1.trans_lt L,U.trans_le T.2⟩
    exact (Set.disjoint_left.mp S₀.disjoint ((label (c u)).1 (down u Q U)) (oldUp u Q L)).elim
  · exact P
  · obtain ⟨u,L,U⟩ := exists_between P
    have Q : u∈Ioo lo hi := ⟨T.1.trans_lt L,U.trans_le Hs.2⟩
    exact (Set.disjoint_left.mp S₀.disjoint (oldDown u Q U) ((label (c u)).2 (up u Q L))).elim

end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualS1_same_old_label_forces_the_original_weak_height_in_its_own_real_tau_fibre
