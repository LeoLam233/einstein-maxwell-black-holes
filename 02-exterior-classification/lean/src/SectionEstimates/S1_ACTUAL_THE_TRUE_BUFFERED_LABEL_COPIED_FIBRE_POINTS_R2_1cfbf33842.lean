import TOD4_TOD5_S1_ACTUAL_THE_RAW_GAMMA_WITH_ITS_TRUE_INVERSE_CATALOGUE_ALSO_OWNS_THE_EXACT_OPEN_OLD_LABEL_BUFFER_R2
import TOD4_TOD5_S1_ACTUAL_CANONICAL_WEAK_SUPPORT_OLD_SIDE_BANDS_KEEP_ONLY_THE_CORRECT_ORIGINAL_HORIZON
import TOD6_HORIZON_ACTUAL_SEPARATED_INTERIOR_CANONICAL_GERM_R3
namespace EMClassification
open Set Filter Function Topology Tod4
open scoped Topology Manifold ContDiff
noncomputable section
variable {M S Y : Type*} [TopologicalSpace M] [TopologicalSpace Y]
  [ChartedSpace SpaceTimeModel M] [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

set_option maxHeartbeats 7100000 in
/-- The actual selected old-side label controls nearby points
on the same continuous copied fibre whenever those points
are in the genuinely copied DOC. Use the original closed
embedding of the label carrier; an ambient projection
alone would not distinguish the two sides at a corner. -/
theorem ActualS1RawCatalogueWithOriginalOpenLabelBuffer.actual_old_side_filter_on_a_true_retained_contact_read_by_a_continuous_copy_gives_the_original_side_of_all_nearby_DOC_points
    {H : ClassificationInput (M:=M) (S:=S)} {x : H.cutInExterior}
    {sides : ActualS1RetainedOriginalSides H x.val} {C : Set (ActualS1OriginalLabel H)}
    (B : ActualS1RawCatalogueWithOriginalOpenLabelBuffer H x sides C) :
    let G := B.catalogue.data.core
    let E := (Subtype.val : G.Q→M) ⁻¹' G.D₀
    ∀ (η : Y→G.Q) (y : Y) (_ηC : ContinuousAt η y)
      (l : G.labels),η y=(G.i l).val→
    ∀ (P : Set H.outside) (_Po : IsOpen P),l.val∈actualS1OriginalLabelledOldSideBand H x.val P →
      ∀ᶠ z in 𝓝 y,η z∈E→G.π (η z).val∈(Subtype.val : H.outside→M) '' P := by
  intro G E η y ηC l same P Po side
  let P' := (Subtype.val : H.outside→M) '' P
  let Ξ : Set (ActualS1OriginalLabel H) := OriginalExteriorSideGerm.germOpen P'
  let L : Set G.K := (Subtype.val : G.K→ActualS1OriginalLabel H) ⁻¹' Ξ
  have P'O : IsOpen P' := H.actualOutside_isOpen.isOpenMap_subtype_val _ Po
  have LO : IsOpen L := (OriginalExteriorSideGerm.isOpen_germ _ P'O).preimage continuous_subtype_val
  obtain ⟨O,OO,read⟩ := G.fE.isEmbedding.isInducing.isOpen_iff.mp LO
  have jL : G.J l∈L := by
    change (G.J l).val∈Ξ
    rw [G.J_is_label]
    exact side.1
  have fJ : G.f (G.J l)∈O := by
    change G.J l∈G.f ⁻¹' O
    rw [read]
    exact jL
  have ηO : (η y).val∈O := by
    rw [same,G.copied]
    exact fJ
  have ηN : ∀ᶠ z in 𝓝 y,(η z).val∈O :=
    (continuous_subtype_val.continuousAt.comp ηC).eventually (OO.eventually_mem ηO)
  filter_upwards [ηN] with z Z ZE
  have D : (η z).val∈G.D₀ := ZE
  rw [G.visible] at D
  obtain ⟨k,K,Ek⟩ := D.2
  have kO : k∈G.f ⁻¹' O := by change G.f k∈O; rwa [Ek]
  rw [read] at kO
  have h : P'∈𝓝 k.val.point := by
    have A : P'∈k.val.germ := kO
    rw [original_exterior_interior_all_label_filters_are_actual_nhds H.outside k.val K.2] at A
    exact A
  have Lk : G.f k∈G.Q := Ek.symm ▸ (η z).property
  rw [←Ek,B.original_label_read k Lk]
  exact mem_of_mem_nhds h
end
end EMClassification
#print axioms EMClassification.ActualS1RawCatalogueWithOriginalOpenLabelBuffer.actual_old_side_filter_on_a_true_retained_contact_read_by_a_continuous_copy_gives_the_original_side_of_all_nearby_DOC_points
