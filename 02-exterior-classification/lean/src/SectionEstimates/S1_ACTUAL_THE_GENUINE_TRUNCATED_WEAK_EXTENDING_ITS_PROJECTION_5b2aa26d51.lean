import TOD4_TOD5_S1_ACTUAL_AN_OPEN_SATURATED_ORIGINAL_END_COLLAR_SEPARATES_THE_COMPACT_ARTIFICIAL_RIM_FROM_THE_SAME_OLD_CUT_R2

namespace EMClassification
open Set Filter Function Topology Tod4
open scoped Topology Manifold ContDiff
noncomputable section
variable {M S Y : Type*} [TopologicalSpace M] [T2Space M] [TopologicalSpace Y]
  [ChartedSpace SpaceTimeModel M] [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S] [MeasurableSpace M] [BorelSpace M]

set_option maxHeartbeats 2800000 in
/-- After the actual weak graph has been built as a section of the
true short projection, find the compact artificial rim using that
projection *only on the attained graph*. Subtract the original
open stationary far tube, retain the original two closed sign bands,
and never choose a projection on any other exterior label. -/
theorem ClassificationInput.actualS1_true_compact_weak_graph_owns_the_artificial_rim_and_both_sign_bands_using_its_projection_only_on_its_graph
    (H : ClassificationInput (M:=M) (S:=S)) (hCore : H.OriginalMarkedCofinalCore) (x : H.cutInExterior)
    (S₀ : ActualS1RetainedOriginalSides H x.val) :
    let L := ActualS1OriginalLabel H
    ∃ r₀>H.R,∀ r≥r₀,∀ s>H.R,s<r →
      let K := H.actualS1SelectedTruncatedOldClosure x r
      let T := saturation H.flow (endTail H.selectedEnd.ι s)
      ∀ (A : Set Y) (G : Set L),IsCompact G→
      ∀ (p : G→Y),Continuous p→(∀ z : G,z.val∈K→p z∈interior A)→
      let R := (Subtype.val : G→L) '' {z : G|p z∈frontier A∧z.val.point∉T}
      IsOpen T∧IsCompact R∧R⊆G∧
      R⊆(closure (actualS1OriginalInteriorLabels H (H.cutComponent x.val)))ᶜ ∧
      ∃ (UP UF AP AF : Set L),
        let P := actualS1OriginalLabelledOldSideBand H x.val S₀.past
        let F := actualS1OriginalLabelledOldSideBand H x.val S₀.future
        IsOpen UP∧IsOpen UF∧IsCompact AP∧IsCompact AF∧Disjoint AP AF∧
        R∩P⊆UP∧R∩F⊆UF∧G∩UP⊆AP∧G∩UF⊆AF∧AP⊆G∩P∧AF⊆G∩F := by
  intro L
  let old := H.otherEndActualSeparatedOriginalCut x.val
  have se : actualS1OriginalInteriorLabels H (H.cutComponent x.val)=old := by
    ext l
    constructor
    · rintro ⟨z,Z,E⟩
      exact ⟨z,Z,E.symm⟩
    · rintro ⟨z,Z,E⟩
      exact ⟨z,Z,E.symm⟩
  obtain ⟨r₀,hR,h⟩ := H.actualS1_true_far_truncations_retain_the_same_labelled_old_cut_closure_off_the_closed_tail hCore x
  refine ⟨r₀,hR,?_⟩
  intro r rr s sH sr K T A G GC p PC hear R
  have To : IsOpen T := H.actualS1_same_selected_end_has_its_genuine_open_stationary_collar_at_every_farther_radius s sH
  let E : Set G := {z | p z∈frontier A∧z.val.point∉T}
  have EC : IsClosed E := (isClosed_frontier.preimage PC).inter
    (To.isClosed_compl.preimage (OriginalExteriorSideGerm.point_continuous.comp continuous_subtype_val))
  let _ : CompactSpace G := isCompact_iff_compactSpace.mp GC
  have RC : IsCompact R := EC.isCompact.image continuous_subtype_val
  have RG : R⊆G := by rintro _ ⟨z,_,rfl⟩; exact z.property
  have miss : R⊆(closure (actualS1OriginalInteriorLabels H (H.cutComponent x.val)))ᶜ := by
    rintro _ ⟨z,⟨P,Z⟩,rfl⟩ O
    rw [se] at O
    obtain ⟨_,_,_,_,E⟩ := h r rr
    have NZ : z.val∉OriginalExteriorSideGerm.point ⁻¹' (H.selectedEnd.ι '' {v : SpaceModel | r≤‖v‖}) := by
      rintro ⟨v,V,E⟩
      have I : H.selectedEnd.ι v∈endTail H.selectedEnd.ι s :=
        ⟨v,sr.trans_le V,rfl⟩
      exact Z ⟨0,H.selectedEnd.ι v,I,(H.flow.zero _).trans E⟩
    have both : z.val∈closure old∩(OriginalExteriorSideGerm.point ⁻¹'
        (H.selectedEnd.ι '' {v : SpaceModel | r≤‖v‖}))ᶜ := ⟨O,NZ⟩
    rw [E] at both
    exact P.2 (hear z both.1)
  obtain ⟨UP,UF,AP,AF,UPo,UFo,APc,AFc,DS,Rp,Rf,Gp,Gf,PG,FG,_,_⟩ :=
    H.actualS1_same_artificial_rim_has_two_compact_distinct_original_sign_bands x.val S₀ G R GC RC RG miss
  exact ⟨To,RC,RG,miss,UP,UF,AP,AF,UPo,UFo,APc,AFc,DS,Rp,Rf,Gp,Gf,PG,FG⟩

end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualS1_true_compact_weak_graph_owns_the_artificial_rim_and_both_sign_bands_using_its_projection_only_on_its_graph
