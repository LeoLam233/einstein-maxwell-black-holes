import TOD4_TOD5_S1_ACTUAL_THE_RAW_GAMMA_WITH_ITS_TRUE_INVERSE_CATALOGUE_ALSO_OWNS_THE_EXACT_OPEN_OLD_LABEL_BUFFER_R2
import TOD4_TOD5_S1_ACTUAL_THE_FIRST_COPIED_OPEN_EXTERIOR_PROJECTS_AS_ONE_TRUE_OPEN_EMBEDDING_INTO_THE_ORIGINAL_DOC_R3
import TOD4_TOD5_S1_ACTUAL_THE_CLOSED_COMPACT_LABELLED_BAND_KEEPS_THE_CLOSURE_OF_ITS_PHYSICAL_DOC_IMAGE_IN_THE_ORIGINAL_COPY_R2
namespace EMClassification
open Set Function Filter Topology Tod4
open scoped Topology ContDiff Manifold
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace SpaceTimeModel M] [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S] [MeasurableSpace M] [BorelSpace M]

/-- The same certificate used to get the weak contact and its
smoothing charts also gives the actual global open embedding
of its copied DOC, with every relative physical compact-band
limit lifting back to a visible point in that very band.
Nothing is asserted about injectivity on distinct boundary
labels. -/
theorem ActualS1RawCatalogueWithOriginalOpenLabelBuffer.actual_the_same_authentic_native_buffer_descends_the_open_DOC_and_keeps_its_own_compact_band_limits
    {H : ClassificationInput (M:=M) (S:=S)} {x : H.cutInExterior}
    {sides : ActualS1RetainedOriginalSides H x.val} {C : Set (ActualS1OriginalLabel H)}
    (B : ActualS1RawCatalogueWithOriginalOpenLabelBuffer H x sides C) :
    let G := B.catalogue.data.core
    let P := G.π∘(Subtype.val : G.Q→M)
    let E := (Subtype.val : G.Q→M) ⁻¹' G.D₀
    IsOpenEmbedding (fun q : E=>(⟨P q.val,B.outside q.property⟩ : H.outside)) ∧
      ∀ (K : Set G.Q),IsCompact K→K⊆B.buffer→
        ∀ V : Set H.outside,
          (∀ q∈V,∃ l∈K∩E,P l=q.val) →
          ∀ q∈closure V,∃ l∈K∩E,P l=q.val := by
  intro G P E
  have DQ : G.D₀⊆G.Q := by rw [G.visible]; exact inter_subset_left
  let j (q : G.D₀) : E := ⟨⟨q.val,DQ q.property⟩,q.property⟩
  let e : E≃ₜ G.D₀ :=
    { toFun := fun q=>⟨q.val.val,q.property⟩
      invFun := j
      left_inv := fun _=>Subtype.ext (Subtype.ext rfl)
      right_inv := fun _=>Subtype.ext rfl
      continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }
  have Dp : MapsTo G.π G.D₀ H.outside := fun q Q=>B.outside (j ⟨q,Q⟩).property
  have ep := H.actualS1_the_first_copied_open_exterior_projects_as_one_open_embedding_into_the_original_DOC
    G.K G.f G.fE.isEmbedding G.Q G.D₀ G.D₀_open G.visible G.π B.original_label_read Dp
  have pe : IsOpenEmbedding (fun q : E=>(⟨P q.val,B.outside q.property⟩ : H.outside)) :=
    ep.comp e.isOpenEmbedding
  refine ⟨pe,?_⟩
  intro K KC KB V read
  exact actualS1_true_relative_physical_DOC_closure_of_the_open_band_has_a_point_in_its_same_closed_copied_visible_band
    H.outside E K KC P B.physical.continuousOn V read
    (fun q Q=>B.exact_in_buffer q ⟨KB Q.1,Q.2⟩)
end
end EMClassification
#print axioms EMClassification.ActualS1RawCatalogueWithOriginalOpenLabelBuffer.actual_the_same_authentic_native_buffer_descends_the_open_DOC_and_keeps_its_own_compact_band_limits
