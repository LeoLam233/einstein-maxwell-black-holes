import TOD4_TOD5_S1_ACTUAL_ONE_TRUE_COLLARED_GAMMA_RETAINS_EVERY_ORIGINAL_SECOND_CLOCK_CHART_AND_ITS_SIGNED_RIMS_R4
import TOD4_TOD5_S1_ACTUAL_THE_SAME_ORIGINAL_WEAK_SECTION_IS_GENUINELY_SMOOTH_SPACELIKE_ON_AN_OPEN_OLD_ANNULAR_ROOM_R4

namespace EMClassification
open Set Filter Function Topology Tod4
open scoped Topology ContDiff Manifold
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace SpaceTimeModel M] [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S] [MeasurableSpace M] [BorelSpace M]

set_option maxHeartbeats 18500000 in
/-- Classify the actual compact transverse frontier of the same
Gamma. If it sees the selected stationary far tube, its weak
graph point is already on the old cut and is beyond the genuine
closed truncation. Otherwise it carries exactly one of the
retained two original signed labels. On a compact working
collar the fixed far region and the nonsmooth old boundary
region are compact and disjoint, allowing the true cutoff to
be selected without paying any new spacelike margin in the
fixed annulus. -/
theorem ActualS1RawCatalogueWithOriginalOpenLabelBuffer.actual_the_unchanged_old_annulus_and_two_genuine_labels_cover_the_transverse_rim_of_its_own_Gamma
    {H : ClassificationInput (M:=M) (S:=S)} {x : H.cutInExterior}
    {sides : ActualS1RetainedOriginalSides H x.val}
    (core : H.OriginalMarkedCofinalCore) :
    ∃ R₀>H.R,∀ R≥R₀,
      ∀ B : ActualS1RawCatalogueWithOriginalOpenLabelBuffer H x sides (H.actualS1SelectedTruncatedOldClosure x R),
      let G := B.catalogue.data.core
      let T := actualS1ShortLocalFlowSetoid G.U G.φ G.r G.T
      let p : G.U→Quotient T := Quotient.mk T
      let P := G.π∘(Subtype.val : G.Q→M)
      let E := (Subtype.val : G.Q→M) ⁻¹' G.D₀
      let D := p '' (Subtype.val ⁻¹' E)
      let Y : Set (Quotient T) := G.W∩closure D
      let qphys := fun y : Y=>P (G.Γ y).val
      let Far : Set M := H.selectedEnd.ι '' {u : SpaceModel|R≤‖u‖}
      ∀ (K L : Set (Quotient T)),IsCompact K→IsCompact L→L⊆K→
        (∀ l : G.labels,l.val∈H.actualS1SelectedTruncatedOldClosure x R→p (G.i l)∈interior L)→
        ∀ (s : ℝ), (H.R < s) → (s < R) →
          let A := ((Subtype.val : Y→Quotient T) ⁻¹' K)∩qphys ⁻¹' Far
          let B₀ := ((Subtype.val : Y→Quotient T) ⁻¹' K)∩qphys ⁻¹' H.outsideᶜ
          IsCompact A∧IsCompact B₀∧Disjoint A B₀∧
          (∀ y : Y,y.val∈frontier (interior L)→
            (y∈A) ∨ ∃ l : G.labels,G.i l=G.Γ y∧
              l.val.point∉saturation H.flow (endTail H.selectedEnd.ι s) ∧
              (l.val∈actualS1OriginalLabelledOldSideBand H x.val sides.past ∨
                l.val∈actualS1OriginalLabelledOldSideBand H x.val sides.future)) := by
  classical
  obtain ⟨a,aH,oldCut⟩ := H.actualS1_true_far_truncations_retain_the_same_labelled_old_cut_closure_off_the_closed_tail core x
  obtain ⟨b,bH,closedTail⟩ := H.other_end_actual_selected_closed_tail_is_closed_in_ambient
  refine ⟨max a b,aH.trans_le (le_max_left _ _),?_⟩
  intro R big B G T p P E D Y qphys Far K L KC LC LK old s sH _sR A B₀
  have aR : a≤R := (le_max_left a b).trans big
  have bR : b≤R := (le_max_right a b).trans big
  have FarC : IsClosed Far := closedTail R bR
  have RC : H.R<R := aH.trans_le aR
  have FarD : Far⊆H.outside := by
    rintro _ ⟨u,U,rfl⟩
    exact H.saturation_inside ⟨0,H.selectedEnd.ι u,⟨u,RC.trans_le U,rfl⟩,H.flow.zero _⟩
  have physical : Continuous qphys := B.physical.comp (continuous_subtype_val.comp G.ΓE.continuous)
  let K₀ : Set Y := Subtype.val ⁻¹' K
  have K₀C : IsCompact K₀ := by
    have E : (Subtype.val : Y→Quotient T) '' K₀=K∩Y := by
      ext y
      constructor
      · rintro ⟨y,Yk,rfl⟩
        exact ⟨Yk,y.property⟩
      · intro yK
        exact ⟨⟨y,yK.2⟩,yK.1,rfl⟩
    let _ : T2Space (Quotient T) := G.baseT2
    have YC : IsClosed Y := G.Wc.isClosed.inter isClosed_closure
    exact Subtype.isCompact_iff.mpr (E.symm ▸ KC.inter_right YC)
  have AC : IsCompact A := K₀C.inter_right (FarC.preimage physical)
  have BC : IsCompact B₀ := K₀C.inter_right (H.actualOutside_isOpen.isClosed_compl.preimage physical)
  have AB : Disjoint A B₀ := Set.disjoint_left.mpr (fun y Y W=>W.2 (FarD Y.2))
  let S₀ := H.otherEndActualSeparatedOriginalCut x.val
  have asCut : actualS1OriginalInteriorLabels H (H.cutComponent x.val)=S₀ := by
    ext l
    constructor
    · rintro ⟨q,Q,E⟩
      exact ⟨q,Q,E.symm⟩
    · rintro ⟨q,Q,E⟩
      exact ⟨q,Q,E.symm⟩
  have Lc : IsClosed L := by
    let _ : T2Space (Quotient T) := G.baseT2
    exact LC.isClosed
  have frontier' (y : Quotient T) (Y : y∈frontier (interior L)) : y∈frontier L := by
    have l : y∈closure L := closure_mono interior_subset Y.1
    have notI : y∉interior L := by
      simpa only [interior_interior] using Y.2
    exact ⟨l,notI⟩
  obtain ⟨_,_,_,_,cutEq⟩ := oldCut R aR
  have forbid (y : Y) (Yf : y.val∈frontier (interior L)) (l : G.labels) (E : G.i l=G.Γ y)
      (lC : l.val∈closure S₀) : l.val.point∈Far := by
    by_contra notFar
    have P : l.val∈closure S₀∩(OriginalExteriorSideGerm.point ⁻¹' Far)ᶜ := ⟨lC,notFar⟩
    rw [cutEq] at P
    have qI := old l P.1
    have qVal : p (G.Γ y) = y.val := G.Γp y
    exact (frontier' y.val Yf).2 (qVal ▸ (E ▸ qI))
  obtain ⟨_,cover⟩ := H.actualS1_true_old_sign_bands_partition_the_complement_of_the_same_labelled_old_cut x.val sides
  refine ⟨AC,BC,AB,?_⟩
  intro y Yf
  obtain ⟨l,E⟩ : G.Γ y∈range G.i := G.labelGraph.symm ▸ mem_range_self y
  have eq : qphys y=l.val.point := by
    change P (G.Γ y).val=l.val.point
    rw [←E]
    exact G.trueProjection l
  by_cases zFar : l.val.point∈Far
  · refine Or.inl ⟨LK (Lc.closure_eq ▸ (frontier' y.val Yf).1), ?_⟩
    change qphys y ∈ Far
    rw [eq]
    exact zFar
  · have notOld : l.val∉closure S₀ := fun lC=>zFar (forbid y Yf l E lC)
    have notTube : l.val.point∉saturation H.flow (endTail H.selectedEnd.ι s) := by
      rintro ⟨t,m,⟨u,U,um⟩,endAt⟩
      have out : l.val.point∈H.outside :=
        H.saturation_inside ⟨t,m,⟨u,sH.trans U,um⟩,endAt⟩
      have cut := H.actualS1_labelled_weak_support_reads_the_old_cut_in_the_actual_exterior
        x.val x.property sides l.val (G.labelSupport l.property) out
      exact notOld (subset_closure ⟨⟨l.val.point,out⟩,cut,rfl⟩)
    have cls : l.val∈(closure (actualS1OriginalInteriorLabels H (H.cutComponent x.val)))ᶜ := by
      rwa [asCut]
    rw [←cover] at cls
    exact Or.inr ⟨l,E,notTube,cls⟩

end
end EMClassification
#print axioms EMClassification.ActualS1RawCatalogueWithOriginalOpenLabelBuffer.actual_the_unchanged_old_annulus_and_two_genuine_labels_cover_the_transverse_rim_of_its_own_Gamma
