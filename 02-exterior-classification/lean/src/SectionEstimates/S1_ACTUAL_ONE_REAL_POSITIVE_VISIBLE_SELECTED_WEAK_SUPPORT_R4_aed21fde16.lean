import TOD4_TOD5_S1_ACTUAL_CLOSURE_IN_THE_FIRST_COPIED_DOC_READS_THE_SAME_ORIGINAL_LABEL_FOR_EVERY_OLD_SIDE_R2
import TOD4_TOD5_S1_ACTUAL_A_WEAK_CONTACT_IS_ITS_REAL_OLD_CUT_OR_THE_CORRECT_SAME_COPY_RIM_CLOSURE
import DOC_SET_GEOMETRY_R2

open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification
open Tod4
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

set_option maxHeartbeats 2300000 in
/-- Every noncollapsed weak contact in a true copied product
lies in the original canonical *labelled* support. The clock
orders prove the two actual horizon kinds. The contact's
original label is read in the same first carrier and the old
side is a genuinely returning one-sided closed stratum in
that carrier, not an ambient reassignment. -/
theorem ClassificationInput.actualS1_positive_visible_true_weak_contact_belongs_to_its_own_canonical_original_label_support
    (H : ClassificationInput (M:=M) (S:=S)) (x : H.cutInExterior)
    (S₀ : ActualS1RetainedOriginalSides H x.val) :
    let L := ActualS1OriginalLabel H
    ∀ (K : Set L) (f : K→M) (_FE : IsClosedEmbedding f)
      (Q : Set M) (π : M→M) (_back : ∀ z : K,f z∈Q→π (f z)=z.val.point)
      (k : K) (_kI : k.val∈interior K) (_kQ : f k∈Q)
      (v : ℝ→M) (lo hi w : ℝ) (_gap : lo<hi) (_W : w∈Icc lo hi)
      (_vw : v w=f k) (_c : ContinuousAt v w),
      let D₀ := Q∩f '' (Subtype.val ⁻¹' (interior K∩{z : L|z.point∈H.outside}))
      (∀ t∈Ioo lo hi,v t∈D₀ ∧ ∃ b : H.outside,b.val=π (v t) ∧
        (b∈H.cutComponent x.val↔w=t)∧(t<w→b∈S₀.past)∧(w<t→b∈S₀.future)) →
      ((w=lo∨w=hi)→v w∉D₀) →
      (∀ t∈Ioo lo hi,t<w→Chronological H.g H.timeDirection (π (v t)) (π (v w))) →
      (∀ t∈Ioo lo hi,w<t→Chronological H.g H.timeDirection (π (v w)) (π (v t))) →
      k.val∈actualS1OriginalLabelledWeakSupport H x.val S₀ := by
  intro L K f FE Q π back k kI kQ v lo hi w gap W vw cv D₀ old outside down up
  let A (S : Set H.outside) : Set M := D₀∩π ⁻¹' ((Subtype.val : H.outside→M) '' S)
  have read (S : Set H.outside) (T : v w∈closure (A S)) :
      k.val∈closure (actualS1OriginalInteriorLabels H S) := by
    obtain ⟨j,J,E⟩ := H.actualS1_first_copied_DOC_transfers_every_true_old_side_closure_to_its_own_original_label
      K f FE Q π back S T
    have eq : j=k := FE.isEmbedding.injective (E.trans vw)
    exact eq ▸ J
  have B : π (v w)=k.val.point := by rw [vw,back k kQ]
  have N (D : w=lo∨w=hi) : k.val.point∉H.outside := by
    intro E
    apply outside D
    rw [vw]
    exact ⟨kQ,⟨k,⟨kI,E⟩,rfl⟩⟩
  let P := chronoPast H.g H.timeDirection H.saturatedEnd
  let F := chronoFuture H.g H.timeDirection H.saturatedEnd
  have DPF : H.outside=P∩F := rfl
  have clos := original_actual_side_germ_base_point_in_exterior_closure H.outside k.val
  have KP : k.val.point∈closure P := closure_mono (by rw [DPF]; exact inter_subset_left) clos
  have KF : k.val.point∈closure F := closure_mono (by rw [DPF]; exact inter_subset_right) clos
  have facts (t : ℝ) (T : t∈Ioo lo hi) : (v t∈A (H.cutComponent x.val)↔w=t)∧
      (t<w→v t∈A S₀.past)∧(w<t→v t∈A S₀.future) := by
    obtain ⟨D,b,B,C,P,F⟩ := old t T
    refine ⟨⟨?_,fun E=>⟨D,⟨b,C.mpr E,B⟩⟩⟩,fun h=>⟨D,⟨b,P h,B⟩⟩,fun h=>⟨D,⟨b,F h,B⟩⟩⟩
    rintro ⟨_,⟨b',C',B'⟩⟩
    have Q : b'=b := Subtype.ext (B'.trans B.symm)
    exact C.mp (Q ▸ C')
  rcases actualS1_real_positive_vertical_weak_height_pays_either_old_graph_or_its_true_one_sided_closure
    (A S₀.past) (A S₀.future) (A (H.cutComponent x.val)) v lo hi w gap W cv facts with C|⟨h,C⟩|⟨l,C⟩
  · exact Or.inl (Or.inl (Or.inl (read _ (subset_closure C))))
  · obtain ⟨t,A₀,A₁⟩ := exists_between gap
    obtain ⟨_,b,E,_,_,_⟩ := old t ⟨A₀,A₁⟩
    obtain ⟨z,Z,I⟩ := (show b.val∈P∩F from DPF ▸ b.property).2
    have T := down t ⟨A₀,A₁⟩ (h.symm ▸ A₁)
    rw [←E,B] at T
    have Hp : k.val.point∈F := ⟨z,Z,chronological_trans H.g H.timeDirection I T⟩
    have arc : k.val.point∈H.HplusClosed := by
      refine ⟨KP,?_⟩
      intro p
      apply N (Or.inr h)
      exact ⟨interior_subset p,Hp⟩
    exact Or.inl (Or.inl (Or.inr ⟨arc,read _ C⟩))
  · obtain ⟨t,A₀,A₁⟩ := exists_between gap
    obtain ⟨_,b,E,_,_,_⟩ := old t ⟨A₀,A₁⟩
    obtain ⟨z,Z,I⟩ := (show b.val∈P∩F from DPF ▸ b.property).1
    have T := up t ⟨A₀,A₁⟩ (l.symm ▸ A₀)
    rw [←E,B] at T
    have Hm : k.val.point∈P := ⟨z,Z,chronological_trans H.g H.timeDirection T I⟩
    have arc : k.val.point∈H.HminusClosed := by
      refine ⟨KF,?_⟩
      intro p
      apply N (Or.inl l)
      exact ⟨Hm,interior_subset p⟩
    exact Or.inl (Or.inr ⟨arc,read _ C⟩)

end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualS1_positive_visible_true_weak_contact_belongs_to_its_own_canonical_original_label_support

