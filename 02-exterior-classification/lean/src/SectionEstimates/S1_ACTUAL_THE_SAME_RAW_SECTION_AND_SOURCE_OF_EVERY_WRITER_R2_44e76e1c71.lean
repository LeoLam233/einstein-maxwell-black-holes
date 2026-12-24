import TOD4_TOD5_S1_ACTUAL_THE_RAW_C30R_TRUNCATION_GLUES_ITS_TRUE_GAMMA_WITH_ITS_EXACT_ORIGINAL_PHYSICAL_SMOOTHING_ROOMS_R3
import TOD4_TOD5_S1_ACTUAL_THE_CONSTRUCTED_COMPACT_GRAPH_IN_THE_REAL_SHORT_SOURCE_PAYS_THE_SECOND_CLOCK_DIRECTLY_FROM_ITS_OWN_ARTIFICIAL_FRONTIER_R3
import TOD6_OTHER_END_ACTUAL_ORIGINAL_CO_FINAL_CORE_EQUIV_EXACT_COVER

import TOD4_TOD5_S1_ACTUAL_THE_TRUE_ARTIFICIAL_LABELLED_RIM_PAYS_ONE_SIGNED_CLOCK_WITH_CLOSED_NATIVE_ROOMS

namespace EMClassification
open Set Function Filter Topology Tod4
open scoped Topology Manifold ContDiff
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace SpaceTimeModel M] [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S] [MeasurableSpace M] [BorelSpace M]

/-- Signed second clock on this particular original compact
graph. It will be used on the corresponding written rooms,
not obtained by choosing a second independent weak section. -/
def ActualS1SameRawSecondClockWithNativeSources
    (H : ClassificationInput (M:=M) (S:=S)) (x : H.cutInExterior)
    (sides : ActualS1RetainedOriginalSides H x.val) (R s : ℝ)
    (G : ActualS1RawConstructedCompactWeakGraph H x sides
      (H.actualS1SelectedTruncatedOldClosure x R)) : Prop :=
  let L := ActualS1OriginalLabel H
  let p := Quotient.mk (actualS1ShortLocalFlowSetoid G.U G.φ G.r G.T)
  let T := saturation H.flow (endTail H.selectedEnd.ι s)
  let Rm := (Subtype.val : G.labels→L) '' {z : G.labels|p (G.i z)∈frontier G.W∧z.val.point∉T}
  let P := actualS1OriginalLabelledOldSideBand H x.val sides.past
  let F := actualS1OriginalLabelledOldSideBand H x.val sides.future
  let i (z : G.labels) : G.Q := (G.i z).val
  let Γ := range i
  IsCompact Rm∧Rm⊆(closure (actualS1OriginalInteriorLabels H (H.cutComponent x.val)))ᶜ∧
  ∃ (UP UF : Set L) (τ₂ : G.Q→ℝ) (J : Finset Γ)
      (A : Γ→OpenPartialHomeomorph G.Q M) (a : Γ→M) (U : Γ→Set G.Q),
    IsOpen UP∧IsOpen UF∧Rm∩P⊆UP∧Rm∩F⊆UF∧Γ⊆⋃ j∈J,U j∧
    (∀ j∈J,IsOpen (U j)∧U j⊆(A j).source∧
       MapsTo (G.π∘(Subtype.val : G.Q→M)) (closure (U j)) (extChartAt STModel (a j)).source∧EqOn (G.π∘(Subtype.val : G.Q→M)) (A j) (A j).source)∧
    (∀ j∈J,ContMDiffOn STModel 𝓘(ℝ,ℝ) ∞ (τ₂∘(A j).symm) ((A j) '' U j))∧
    (∀ j∈J,∀ y∈U j,∀ v : SpaceTimeModel,
      let e := extChartAt STModel (a j)
      let z := e (G.π y.val)
      let g := H.actualS1AuxiliaryWrittenMetric G.V (a j)
      let g₁ := coordTensor H.g (a j)
      chartB g z v v=1→chartB g₁ z v v≤0→
        chartB g₁ z v (writtenTime G.V (a j) z)≤0→
        (1/2:ℝ)≤fderiv ℝ (τ₂∘(A j).symm∘e.symm) z v)∧
    (∀ y : G.labels,y.val∈UF→0<τ₂ (i y))∧(∀ y : G.labels,y.val∈UP→τ₂ (i y)<0)

set_option maxHeartbeats 6800000 in
/-- For every sufficiently far actual truncation, the raw
graph that was already constructed has a second clock on
its own genuine artificial frontier. This works for any
choice of the true compact Γ made by the chart-glue step. -/
theorem ClassificationInput.actualS1_every_given_raw_compact_weak_graph_at_each_adequate_radius_pays_its_own_second_clock_with_native_sources
    (H : ClassificationInput (M:=M) (S:=S)) (x : H.cutInExterior)
    (sides : ActualS1RetainedOriginalSides H x.val) (core : H.OriginalMarkedCofinalCore) :
    ∃ R₀>H.R,∀ R≥R₀,∀ s>H.R,s<R→
      ∀ G : ActualS1RawConstructedCompactWeakGraph H x sides (H.actualS1SelectedTruncatedOldClosure x R),
        ActualS1SameRawSecondClockWithNativeSources H x sides R s G := by
  obtain ⟨R₁,R₁h,far⟩ := H.actualS1_true_far_truncations_retain_the_same_labelled_old_cut_closure_off_the_closed_tail core x
  refine ⟨R₁,R₁h,?_⟩
  intro R RR s sH sR G
  unfold ActualS1SameRawSecondClockWithNativeSources
  intro L p T Rm P F i Γ
  let S₀ := H.otherEndActualSeparatedOriginalCut x.val
  have sameS : actualS1OriginalInteriorLabels H (H.cutComponent x.val)=S₀ := by
    ext l
    constructor
    · rintro ⟨z,Z,E⟩
      exact ⟨z,Z,E.symm⟩
    · rintro ⟨z,Z,E⟩
      exact ⟨z,Z,E.symm⟩
  have To : IsOpen T := H.actualS1_same_selected_end_has_its_genuine_open_stationary_collar_at_every_farther_radius s sH
  have pc : Continuous (p∘G.i) := G.quo.continuous.comp G.labelEmbedding.continuous
  let _ : CompactSpace G.labels := isCompact_iff_compactSpace.mp G.labelCompact
  have Rclosed : IsClosed {z : G.labels|p (G.i z)∈frontier G.W∧z.val.point∉T} :=
    (isClosed_frontier.preimage pc).inter
      (To.isClosed_compl.preimage (OriginalExteriorSideGerm.point_continuous.comp continuous_subtype_val))
  have RC : IsCompact Rm := Rclosed.isCompact.image continuous_subtype_val
  have RG : Rm⊆G.labels := by rintro _ ⟨z,_,rfl⟩; exact z.property
  obtain ⟨_,_,_,_,cuts⟩ := far R RR
  have missing : Rm⊆(closure (actualS1OriginalInteriorLabels H (H.cutComponent x.val)))ᶜ := by
    rintro _ ⟨z,⟨P,Z⟩,rfl⟩ O
    rw [sameS] at O
    have off : z.val∉OriginalExteriorSideGerm.point ⁻¹'
        (H.selectedEnd.ι '' {v : SpaceModel | R≤‖v‖}) := by
      rintro ⟨v,V,E⟩
      have Eside : H.selectedEnd.ι v∈endTail H.selectedEnd.ι s :=
        ⟨v,sR.trans_le V,rfl⟩
      exact Z ⟨0,H.selectedEnd.ι v,Eside,(H.flow.zero _).trans E⟩
    have both : z.val∈closure S₀∩(OriginalExteriorSideGerm.point ⁻¹'
        (H.selectedEnd.ι '' {v : SpaceModel | R≤‖v‖}))ᶜ := ⟨O,off⟩
    rw [cuts] at both
    exact P.2 (G.oldNotRim z both.1)
  have iC : Continuous i := continuous_subtype_val.comp G.labelEmbedding.continuous
  have iI : Injective i := Subtype.val_injective.comp G.labelEmbedding.isEmbedding.injective
  have inv (q : G.Q) (Qh : q∈Γ) :
      ∃ e : OpenPartialHomeomorph G.Q M,q∈e.source∧EqOn (G.π∘(Subtype.val : G.Q→M)) e e.source := by
    obtain ⟨z,rfl⟩ := Qh
    exact G.trueInverse z
  exact ⟨RC,missing,
    H.actualS1_first_copied_width_and_true_compact_artificial_labelled_rim_construct_the_second_strictly_temporal_signed_clock_with_actual_bases
      x sides G.Q G.Qo G.π G.πS.continuousOn G.V G.VS G.width G.labels Rm G.labelCompact RC RG G.labelSupport
      missing i (iC.isClosedEmbedding iI) G.trueProjection inv⟩


/-- The compact graph with its own exact original chartwise
physical heights receives the second clock without any
reselection of Γ, original labels, or temporal charts. -/
theorem ClassificationInput.actualS1_raw_c30r_one_compact_original_weak_graph_owns_all_ambient_sources_of_its_signed_second_clock
    (H : ClassificationInput (M:=M) (S:=S)) (x : H.cutInExterior)
    (sides : ActualS1RetainedOriginalSides H x.val)
    (original : ∃ (c : Fin H.endCount→ℝ) (K : Set M),IsCompact K∧
      (∀ i,(H.finiteEnds i).R₀<c i)∧
      closure (range H.cut.inclusion)=K∪⋃ i,endTail (H.finiteEnds i).ι (c i)∧
      Disjoint K (⋃ i,endTail (H.finiteEnds i).ι (c i))) :
    ∃ R₀>H.R,∀ R≥R₀,∀ s>H.R,s<R→
      ∃ B : ActualS1RawCompactGraphWithExactWrittenGerms H x sides (H.actualS1SelectedTruncatedOldClosure x R),
        ActualS1SameRawSecondClockWithNativeSources H x sides R s B.core := by
  have raw : H.OriginalMarkedCofinalCore :=
    (H.original_marked_cofinal_core_iff_exact_disjoint_cover).mpr original
  obtain ⟨R₀,R₀h,make⟩ := H.actualS1_raw_c30r_compact_weak_graph_keeps_its_own_exact_written_physical_room_at_every_original_short_class
    x sides original
  obtain ⟨R₁,R₁h,second⟩ := H.actualS1_every_given_raw_compact_weak_graph_at_each_adequate_radius_pays_its_own_second_clock_with_native_sources
    x sides raw
  refine ⟨max R₀ R₁,R₀h.trans_le (le_max_left _ _),?_⟩
  intro R RR s sH sR
  obtain ⟨B⟩ := make R ((le_max_left _ _).trans RR)
  exact ⟨B,second R ((le_max_right _ _).trans RR) s sH sR B.core⟩

end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualS1_every_given_raw_compact_weak_graph_at_each_adequate_radius_pays_its_own_second_clock_with_native_sources
#print axioms EMClassification.ClassificationInput.actualS1_raw_c30r_one_compact_original_weak_graph_owns_all_ambient_sources_of_its_signed_second_clock
