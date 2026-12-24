import TOD4_TOD5_S1_ACTUAL_THE_ORIGINAL_COMPACT_CUT_HAS_ONE_OPEN_BUFFER_WHERE_EVERY_RETURNING_CONTACT_READS_ITS_UNIQUE_INTERIOR_LABEL

namespace EMClassification
open Set Filter Function Topology
open Tod4
open scoped Topology Manifold ContDiff
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

set_option maxHeartbeats 2450000 in
/-- No interior label for the weak contact is prescribed: at a noncollapsed
actual cut fibre its own original interior label is recovered in a common
open buffer of the first copied source and pays the canonical old support. -/
theorem ClassificationInput.actualS1_true_weak_contact_in_the_original_open_buffer_recovers_its_own_interior_label_and_actual_canonical_support
    (H : ClassificationInput (M:=M) (S:=S)) (x : H.cutInExterior)
    (S₀ : ActualS1RetainedOriginalSides H x.val) :
    let L := ActualS1OriginalLabel H
    ∀ (K C : Set L) (_KC : C⊆interior K) (f : K→M) (_FE : IsClosedEmbedding f)
      (Q : Set M) (_Qo : IsOpen Q) (_CQ : f '' (Subtype.val ⁻¹' C)⊆Q)
      (π : M→M) (_back : ∀ z : K,f z∈Q→π (f z)=z.val.point),
      let D₀ := Q∩f '' (Subtype.val ⁻¹' (interior K∩{z : L|z.point∈H.outside}))
      ∃ B : Set M,IsOpen B∧f '' (Subtype.val ⁻¹' C)⊆B∧B⊆Q∧
        ∀ (v : ℝ→M) (lo hi w : ℝ),lo<hi→w∈Icc lo hi→v w∈B→ContinuousAt v w →
          (∀ t∈Ioo lo hi,v t∈D₀ ∧ ∃ b : H.outside,b.val=π (v t) ∧
            (b∈H.cutComponent x.val↔w=t)∧(t<w→b∈S₀.past)∧(w<t→b∈S₀.future)) →
          ((w=lo∨w=hi)→v w∉D₀) →
          (∀ t∈Ioo lo hi,t<w→Chronological H.g H.timeDirection (π (v t)) (π (v w))) →
          (∀ t∈Ioo lo hi,w<t→Chronological H.g H.timeDirection (π (v w)) (π (v t))) →
          ∃! k : K,f k=v w∧k.val∈interior K∧k.val∈actualS1OriginalLabelledWeakSupport H x.val S₀ := by
  intro L K C KC f FE Q Qo CQ π back D₀
  have DR : D₀⊆range f := fun _ X => image_subset_range _ _ X.2
  obtain ⟨B,Bo,CB,BQ,BR⟩ :=
    actualS1_one_open_buffer_about_the_original_retained_cut_reads_every_returning_contact_as_its_unique_original_interior_label
      K C KC f FE Q Qo CQ D₀ DR
  refine ⟨B,Bo,CB,BQ,?_⟩
  intro v lo hi w gap W BV cv old NE down up
  have wC : w∈closure (Ioo lo hi) := by rw [closure_Ioo gap.ne]; exact W
  have C' : v w∈closure D₀ := by
    apply mem_closure_iff_nhds.mpr
    intro U U₀
    obtain ⟨t,T,I⟩ := mem_closure_iff_nhds.mp wC _ (cv.tendsto.eventually U₀)
    exact ⟨v t,T,(old t I).1⟩
  obtain ⟨k,⟨F,IK⟩,unique⟩ := BR (v w) ⟨BV,C'⟩
  have KQ : f k∈Q := by rw [F]; exact BQ BV
  have support := H.actualS1_positive_visible_true_weak_contact_belongs_to_its_own_canonical_original_label_support
    x S₀ K f FE Q π back k IK KQ v lo hi w gap W F.symm cv old NE down up
  exact ⟨k,⟨F,IK,support⟩,fun q Q=>unique q ⟨Q.1,Q.2.1⟩⟩

end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualS1_true_weak_contact_in_the_original_open_buffer_recovers_its_own_interior_label_and_actual_canonical_support
