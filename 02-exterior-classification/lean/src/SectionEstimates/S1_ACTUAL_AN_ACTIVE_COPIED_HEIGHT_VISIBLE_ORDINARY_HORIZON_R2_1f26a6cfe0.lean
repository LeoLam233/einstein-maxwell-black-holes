import TOD4_TOD5_S1_ACTUAL_EVERY_RETAINED_ORIGINAL_LABEL_PAYS_ITS_OWN_COPIED_EXTERIOR_CLOSURE_AND_CLOSED_VISIBLE_TIME_FIBRE_R2
import TOD4_TOD5_S1_ACTUAL_ORIGINAL_LABELLED_WEAK_SUPPORT_IS_CLOSED_COMPACT_AND_READS_THE_OLD_CUT_R2

namespace EMClassification.Tod4
open Set Function Filter Topology
open scoped Manifold Topology ContDiff
noncomputable section

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

set_option maxHeartbeats 3400000 in
/-- Membership of a working copied event in the original DOC
is equivalent to its own actual copied visible membership,
provided that the event has its true interior carrier label.
This does not assert the corresponding identity on arbitrary
points of the artificial thickening. -/
theorem actualS1_the_same_copied_working_point_with_an_interior_label_reads_its_actual_DOC_membership
    (H : ClassificationInput (M:=M) (S:=S))
    (K : Set (ActualS1OriginalLabel H)) (f : K→M) (FE : IsClosedEmbedding f)
    (Q D₀ : Set M) (π : M→M)
    (Dread : D₀=Q∩f '' (Subtype.val ⁻¹' (interior K∩{l : ActualS1OriginalLabel H|l.point∈H.outside})))
    (back : ∀ k : K,f k∈Q→π (f k)=k.val.point)
    (k : K) (K₀ : k.val∈interior K) (KQ : f k∈Q) :
    f k∈D₀↔π (f k)∈H.outside := by
  rw [Dread,back k KQ]
  constructor
  · rintro ⟨_,j,⟨_,D⟩,e⟩
    exact (FE.isEmbedding.injective e) ▸ D
  · intro D
    exact ⟨KQ,k,⟨K₀,D⟩,rfl⟩

set_option maxHeartbeats 4200000 in
/-- An actual endpoint already in the exterior closure, but
not in the exterior, is on the visible ordinary sheet when
one real inside event lies immediately to its future or
past along the genuine vertical. No artificial time cap
is used as an original horizon. -/
theorem actualS1_an_active_endpoint_outside_the_DOC_uses_its_real_timelike_vertical_to_select_the_correct_visible_sheet
    (H : ClassificationInput (M:=M) (S:=S)) (q : M)
    (C : q∈closure H.outside) (N : q∉H.outside) :
    ((∃ x∈H.outside,Chronological H.g H.timeDirection q x)→q∈H.Hminus) ∧
    ((∃ x∈H.outside,Chronological H.g H.timeDirection x q)→q∈H.Hplus) := by
  let P := chronoPast H.g H.timeDirection H.saturatedEnd
  let F := chronoFuture H.g H.timeDirection H.saturatedEnd
  have po : IsOpen P := by
    apply isOpen_iff_mem_nhds.mpr
    rintro x ⟨z,Z,X⟩
    have H' := chronologyActualPoint_pastOpen H.g H.g_smooth H.lorentz H.timeDirection
      H.direction_continuous H.timelike_direction z
    exact Filter.mem_of_superset (H'.mem_nhds X) (fun w W=>⟨z,Z,W⟩)
  have fo : IsOpen F := by
    apply isOpen_iff_mem_nhds.mpr
    rintro x ⟨z,Z,X⟩
    have H' := chronologyActualPoint_futureOpen H.g H.g_smooth H.lorentz H.timeDirection
      H.direction_continuous H.timelike_direction z
    exact Filter.mem_of_superset (H'.mem_nhds X) (fun w W=>⟨z,Z,W⟩)
  have cP : q∈closure P := closure_mono (show H.outside⊆P from inter_subset_left) C
  have cF : q∈closure F := closure_mono (show H.outside⊆F from inter_subset_right) C
  constructor
  · rintro ⟨x,X,qx⟩
    obtain ⟨z,Z,xz⟩ := X.1
    have qp : q∈P := ⟨z,Z,chronological_trans H.g H.timeDirection qx xz⟩
    have qf : q∉F := fun FF=>N ⟨qp,FF⟩
    change q∈frontier F∩P
    rw [frontier,fo.interior_eq]
    exact ⟨⟨cF,qf⟩,qp⟩
  · rintro ⟨x,X,xq⟩
    obtain ⟨z,Z,zx⟩ := X.2
    have qf : q∈F := ⟨z,Z,chronological_trans H.g H.timeDirection zx xq⟩
    have qp : q∉P := fun PP=>N ⟨PP,qf⟩
    change q∈frontier P∩F
    rw [frontier,po.interior_eq]
    exact ⟨⟨cP,qp⟩,qf⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_the_same_copied_working_point_with_an_interior_label_reads_its_actual_DOC_membership
#print axioms EMClassification.Tod4.actualS1_an_active_endpoint_outside_the_DOC_uses_its_real_timelike_vertical_to_select_the_correct_visible_sheet
