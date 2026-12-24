import TOD4_TOD5_S1_ACTUAL_THE_SAME_EXACT_ORIGINAL_LABEL_BUFFER_DESCENDS_ITS_WHOLE_TRUE_OPEN_DOC_AND_COMPACT_BAND_LIMITS_R2
import TOD6_HORIZON_ACTUAL_SEPARATED_ACTUAL_COMPLETION_HAUSDORFF_R9

namespace EMClassification
open Set Filter Function Topology Tod4
open scoped Topology ContDiff Manifold
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace SpaceTimeModel M] [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S] [MeasurableSpace M] [BorelSpace M]

set_option maxHeartbeats 17000000 in
/-- The entire selected truncated cut, when it lies in the real
compact copied smoothing band, has exactly the separated closure
obtained by closing its own copied graph. No abstract choice of a
boundary section and no identification of labels by projection:
the recovered true label is the inverse of the original closed
label embedding. This is the input for the smooth finite-face
charts of the same graph. -/
theorem ActualS1RawCatalogueWithOriginalOpenLabelBuffer.actual_the_complete_selected_new_cut_closure_reads_its_own_original_compact_copied_graph
    {H : ClassificationInput (M:=M) (S:=S)} {x : H.cutInExterior}
    {sides : ActualS1RetainedOriginalSides H x.val} {C : Set (ActualS1OriginalLabel H)}
    (B : ActualS1RawCatalogueWithOriginalOpenLabelBuffer H x sides C) :
    let G := B.catalogue.data.core
    let P := G.π∘(Subtype.val : G.Q→M)
    let E := (Subtype.val : G.Q→M) ⁻¹' G.D₀
    ∀ (K : Set G.Q),IsCompact K→K⊆B.buffer→
      ∀ (V : Set H.outside),
      (∀ z∈V,∃ q∈K∩E,P q=z.val) →
      let N := E∩P ⁻¹' ((Subtype.val : H.outside→M) '' V)
      IsCompact (closure N) ∧ closure N⊆K ∧
      ∃ label : ↥(closure N : Set G.Q)→G.K,
        Continuous label∧
        (∀ q,G.f (label q)=q.val.val∧(label q).val.point=P q.val)∧
        range (Subtype.val∘label)=closure (actualS1OriginalInteriorLabels H V) := by
  classical
  intro G P E K KC _KB V inBand N
  let _ : T2Space (ActualS1OriginalLabel H) := H.original_exterior_actual_separated_completion_is_Hausdorff
  have pE := B.actual_the_same_authentic_native_buffer_descends_the_open_DOC_and_keeps_its_own_compact_band_limits.1
  have NK : N⊆K := by
    rintro q ⟨Q,⟨z,Z,pq⟩⟩
    obtain ⟨t,⟨TK,TE⟩,pt⟩ := inBand z Z
    have eq : (⟨q,Q⟩ : E)=⟨t,TE⟩ :=
      pE.injective (Subtype.ext (pq.symm.trans pt.symm))
    have qt : q=t := congrArg (fun u : E=>u.val) eq
    rw [qt]
    exact TK
  have CK : closure N⊆K := closure_minimal NK KC.isClosed
  have Nc : IsCompact (closure N) := KC.of_isClosed_subset isClosed_closure CK
  let h : G.Q→M := Subtype.val
  have fclosed : IsClosed (range G.f) := by
    simpa only [image_univ] using G.fE.isClosedMap (univ : Set G.K) isClosed_univ
  have src : N⊆h ⁻¹' range G.f := by
    intro q Q
    have Z : q.val∈G.D₀ := Q.1
    rw [G.visible] at Z
    obtain ⟨k,_,E⟩ := Z.2
    exact ⟨k,E⟩
  have full : closure N⊆h ⁻¹' range G.f :=
    closure_minimal src (fclosed.preimage continuous_subtype_val)
  let label (q : ↥(closure N : Set G.Q)) : G.K := Classical.choose (full q.property)
  have reads (q : ↥(closure N : Set G.Q)) : G.f (label q)=q.val.val :=
    Classical.choose_spec (full q.property)
  have readP (q : ↥(closure N : Set G.Q)) : (label q).val.point=P q.val := by
    have KQ : G.f (label q)∈G.Q := (reads q).symm ▸ q.val.property
    have E := B.original_label_read (label q) KQ
    rw [reads q] at E
    exact E.symm
  have lC : Continuous label := by
    apply G.fE.isEmbedding.isInducing.continuous_iff.mpr
    have eq : G.f∘label=h∘(Subtype.val : ↥(closure N : Set G.Q)→G.Q) := funext reads
    rw [eq]
    exact continuous_subtype_val.comp continuous_subtype_val
  let l := (Subtype.val : G.K→ActualS1OriginalLabel H)∘label
  have lc : Continuous l := continuous_subtype_val.comp lC
  let _ : CompactSpace ↥(closure N : Set G.Q) := isCompact_iff_compactSpace.mp Nc
  have canonic (q : ↥(closure N : Set G.Q)) (Q : q.val∈N) :
      l q∈actualS1OriginalInteriorLabels H V := by
    obtain ⟨z,Z,zp⟩ := Q.2
    exact ⟨z,Z,zp.trans (readP q).symm⟩
  have inRange : actualS1OriginalInteriorLabels H V⊆range l := by
    rintro a ⟨z,Z,za⟩
    obtain ⟨q,Q,eq⟩ := inBand z Z
    let t : ↥(closure N : Set G.Q) := ⟨q,subset_closure ⟨Q.2,⟨z,Z,eq.symm⟩⟩⟩
    have point : (l t).point=a.point := (readP t).trans (eq.trans za)
    have az : a.point∈H.outside := za ▸ z.property
    have tz : (l t).point∈H.outside := point.symm ▸ az
    have same := original_exterior_side_germs_eq_on_point_and_filter (l t) a point
    have germ :
        (l t).germ=a.germ := by
      rw [original_exterior_interior_all_label_filters_are_actual_nhds H.outside (l t) tz,
        original_exterior_interior_all_label_filters_are_actual_nhds H.outside a az,point]
    exact ⟨t,same germ⟩
  have dense (q : ↥(closure N : Set G.Q)) :
      q∈closure ((Subtype.val : ↥(closure N : Set G.Q)→G.Q) ⁻¹' N) := by
    apply mem_closure_iff_nhds.mpr
    intro U UN
    rw [nhds_subtype_eq_comap] at UN
    obtain ⟨W,WN,cover⟩ := mem_comap.mp UN
    obtain ⟨z,Z,Nz⟩ := mem_closure_iff_nhds.mp q.property W WN
    exact ⟨⟨z,subset_closure Nz⟩,cover Z,Nz⟩
  refine ⟨Nc,CK,label,lC,fun q=>⟨reads q,readP q⟩,?_⟩
  change range l=closure (actualS1OriginalInteriorLabels H V)
  refine subset_antisymm ?_ (closure_minimal inRange (isCompact_range lc).isClosed)
  rintro _ ⟨q,rfl⟩
  exact closure_mono (show l '' ((Subtype.val : ↥(closure N : Set G.Q)→G.Q) ⁻¹' N)⊆
    actualS1OriginalInteriorLabels H V from by rintro _ ⟨p,P,rfl⟩; exact canonic p P)
    (image_closure_subset_closure_image lc ⟨q,dense q,rfl⟩)

end
end EMClassification
#print axioms EMClassification.ActualS1RawCatalogueWithOriginalOpenLabelBuffer.actual_the_complete_selected_new_cut_closure_reads_its_own_original_compact_copied_graph
