import TOD4_TOD5_S1_ACTUAL_THE_ORIGINAL_COMPACT_CUT_HAS_ONE_OPEN_BUFFER_WHERE_EVERY_RETURNING_CONTACT_READS_ITS_UNIQUE_INTERIOR_LABEL
import TOD4_TOD5_S1_ACTUAL_CLOSURE_IN_THE_FIRST_COPIED_DOC_READS_THE_SAME_ORIGINAL_LABEL_FOR_EVERY_OLD_SIDE_R2
import TOD4_TOD5_S1_ACTUAL_NATIVE_CONTACT_OVERLAP_GERMS_CAN_BE_PROVED_ON_THE_ACTUAL_OPEN_TRANSVERSE_ROOM_WITHOUT_EXTENDING_THE_HEIGHT_R2

namespace EMClassification.Tod4
open Set Filter Function Topology
open scoped Topology ContDiff Manifold
noncomputable section

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

set_option maxHeartbeats 4400000 in
/-- In the actual copied open room, there is a single open
buffer containing all its retained native labels. On this
buffer an event approached from the true copied exterior is
there exactly when its physical projection is in the old DOC.
This keeps the original selected label, even if another
label projects to the same horizon event. -/
theorem actualS1_the_raw_copied_old_cut_has_its_open_native_buffer_and_exact_original_exterior_membership
    (H : ClassificationInput (M:=M) (S:=S)) (K C : Set (ActualS1OriginalLabel H)) (CK : C⊆interior K)
    (f : K→M) (FE : IsClosedEmbedding f) (Q : Set M) (Qo : IsOpen Q)
    (CQ : f '' (Subtype.val ⁻¹' C)⊆Q) (π : M→M)
    (back : ∀ k : K,f k∈Q→π (f k)=k.val.point)
    (πS : ContMDiffOn STModel STModel ∞ π Q)
    (D₀ : Set M)
    (read : D₀=Q∩f '' (Subtype.val ⁻¹' (interior K∩{z : ActualS1OriginalLabel H | z.point∈H.outside}))) :
    let P := π∘(Subtype.val : Q→M)
    let E := (Subtype.val : Q→M) ⁻¹' D₀
    Continuous P ∧ MapsTo P E H.outside ∧
    ∃ B : Set Q,IsOpen B ∧ (Subtype.val : Q→M) ⁻¹' (f '' (Subtype.val ⁻¹' C))⊆B ∧
      ∀ q∈B∩closure E,P q∈H.outside→q∈E := by
  intro P E
  have PC : Continuous P := continuousOn_iff_continuous_domRestrict.mp πS.continuousOn
  have vis : MapsTo P E H.outside := by
    intro q Q'
    change q.val∈D₀ at Q'
    rw [read] at Q'
    obtain ⟨Q',k,K',id⟩ := Q'
    change π q.val∈H.outside
    rw [←id,back k (id.symm ▸ Q')]
    exact K'.2
  have DF : D₀⊆range f := by rw [read]; exact inter_subset_right.trans (image_subset_range _ _)
  obtain ⟨B,Bo,CB,_,BL⟩ :=
    actualS1_one_open_buffer_about_the_original_retained_cut_reads_every_returning_contact_as_its_unique_original_interior_label
      K C CK f FE Q Qo CQ D₀ DF
  refine ⟨PC,vis,Subtype.val ⁻¹' B,Bo.preimage continuous_subtype_val,(fun _ Y=>CB Y),?_⟩
  intro q Y P'
  have qC : q.val∈closure D₀ :=
    (actualS1_open_true_transverse_chart_reads_the_actual_relative_visible_closure
      Subtype.val Qo.isOpenEmbedding_subtypeVal D₀ q).mpr Y.2
  obtain ⟨k,⟨id,Ki⟩,_⟩ := BL q.val ⟨Y.1,qC⟩
  have kp : k.val.point=π q.val := by rw [←id,back k (id.symm ▸ q.property)]
  change q.val∈D₀
  rw [read]
  have Pk : k.val.point∈H.outside := by rw [kp]; exact P'
  exact ⟨q.property,k,⟨Ki,Pk⟩,id⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_the_raw_copied_old_cut_has_its_open_native_buffer_and_exact_original_exterior_membership
