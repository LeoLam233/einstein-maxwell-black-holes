import TOD4_TOD5_S1_ACTUAL_AN_ACTIVE_COPIED_HEIGHT_WITH_ITS_ORIGINAL_INTERIOR_LABEL_IS_A_GENUINE_VISIBLE_ORDINARY_HORIZON_R2
import TOD4_TOD5_S1_ACTUAL_THE_ORIGINAL_COMPACT_CUT_HAS_ONE_OPEN_BUFFER_WHERE_EVERY_RETURNING_CONTACT_READS_ITS_UNIQUE_INTERIOR_LABEL
import TOD4_TOD5_S1_ACTUAL_THE_FIRST_COPIED_OPEN_EXTERIOR_PROJECTS_AS_ONE_TRUE_OPEN_EMBEDDING_INTO_THE_ORIGINAL_DOC_R3

namespace EMClassification.Tod4
open Set Filter Function Topology
open scoped Manifold Topology ContDiff
noncomputable section

/-- A compact lifted band rules out escape of the relative
physical DOC closure. One first takes the closed visible
part in the actual same compact copy. Only then is the
physical point read back in the DOC; arbitrary ambient
causal curves are not assumed to have new label lifts. -/
theorem actualS1_true_relative_physical_DOC_closure_of_the_open_band_has_a_point_in_its_same_closed_copied_visible_band
    {M X : Type*} [TopologicalSpace M] [T2Space M] [TopologicalSpace X]
    (D : Set M) (E L : Set X) (LC : IsCompact L)
    (π : X→M) (πC : ContinuousOn π L)
    (W : Set D) (read : ∀ z∈W,∃ q∈L∩E,π q=z.val)
    (keep : ∀ q∈L∩closure E,π q∈D→q∈E) :
    ∀ x∈closure W,∃ q∈L∩E,π q=x.val := by
  let A := π '' (L∩closure E)
  have Ac : IsCompact (L∩closure E) := LC.inter_right isClosed_closure
  have OC : IsClosed A := (Ac.image_of_continuousOn (πC.mono inter_subset_left)).isClosed
  have W₀ : W⊆(Subtype.val : D→M) ⁻¹' A := by
    intro z Z
    obtain ⟨q,Q,e⟩ := read z Z
    exact ⟨q,⟨Q.1,subset_closure Q.2⟩,e⟩
  have A' : closure W⊆(Subtype.val : D→M) ⁻¹' A :=
    closure_minimal W₀ (OC.preimage continuous_subtype_val)
  intro x X
  obtain ⟨q,Q,e⟩ := A' X
  have QD : π q∈D := e.symm ▸ x.property
  exact ⟨q,⟨Q.1,keep q Q QD⟩,e⟩

variable {M S : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

set_option maxHeartbeats 3600000 in
/-- Use the genuine open copied buffer about the original
truncated compact label family to verify the no-escape
hypothesis of the preceding physical DOC closure lemma.
The lift at a limiting DOC point is compelled by the
original interior label and its copied exterior condition. -/
theorem actualS1_the_original_retained_label_buffer_keeps_every_compact_band_DOC_limit_on_the_same_open_visible_copy
    (H : ClassificationInput (M:=M) (S:=S))
    (K C : Set (ActualS1OriginalLabel H)) (CK : C⊆interior K)
    (f : K→M) (FE : IsClosedEmbedding f) (Q D₀ : Set M) (Qo : IsOpen Q)
    (CQ : f '' (Subtype.val ⁻¹' C)⊆Q) (π : M→M)
    (ref : ∀ k : K,f k∈Q→π (f k)=k.val.point)
    (read : D₀=Q∩f '' (Subtype.val ⁻¹' (interior K∩{z : ActualS1OriginalLabel H|z.point∈H.outside}))) :
    ∃ O : Set M,IsOpen O∧f '' (Subtype.val ⁻¹' C)⊆O∧O⊆Q∧
      ∀ (L : Set M) (_LC : IsCompact L) (_LO : L⊆O) (_πC : ContinuousOn π L)
        (W : Set H.outside),
        (∀ z∈W,∃ q∈L∩D₀,π q=z.val) →
        ∀ x∈closure W,∃ q∈L∩D₀,π q=x.val := by
  have DR : D₀⊆range f := by
    rw [read]
    rintro _ ⟨_,j,_,rfl⟩
    exact mem_range_self j
  obtain ⟨O,OO,CO,OQ,OL⟩ :=
    actualS1_one_open_buffer_about_the_original_retained_cut_reads_every_returning_contact_as_its_unique_original_interior_label
      K C CK f FE Q Qo CQ D₀ DR
  refine ⟨O,OO,CO,OQ,?_⟩
  intro L LC LO πC W Wref
  apply actualS1_true_relative_physical_DOC_closure_of_the_open_band_has_a_point_in_its_same_closed_copied_visible_band
    H.outside D₀ L LC π πC W Wref
  intro q Qq qD
  obtain ⟨j,fj,Ij⟩ := (OL q ⟨LO Qq.1,Qq.2⟩).exists
  have jQ : f j∈Q := fj.symm ▸ OQ (LO Qq.1)
  have J : π (f j)∈H.outside := fj.symm ▸ qD
  exact fj ▸ (actualS1_the_same_copied_working_point_with_an_interior_label_reads_its_actual_DOC_membership
    H K f FE Q D₀ π read ref j Ij jQ).mpr J

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_true_relative_physical_DOC_closure_of_the_open_band_has_a_point_in_its_same_closed_copied_visible_band
#print axioms EMClassification.Tod4.actualS1_the_original_retained_label_buffer_keeps_every_compact_band_DOC_limit_on_the_same_open_visible_copy
