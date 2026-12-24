import TOD4_TOD5_S1_ACTUAL_THE_RAW_GAMMA_WITH_ITS_TRUE_INVERSE_CATALOGUE_ALSO_OWNS_THE_EXACT_OPEN_OLD_LABEL_BUFFER_R2
import TOD4_TOD5_S1_ACTUAL_TWO_NESTED_COMPACT_TRANSVERSE_CORES_EXIST_INSIDE_ANY_OPEN_PART_OF_THE_TRUE_CHART_SPAN
namespace EMClassification
open Set Function Filter Topology Tod4
open scoped Topology ContDiff Manifold
noncomputable section
variable {M S : Type*} [TopologicalSpace M]
  [ChartedSpace SpaceTimeModel M] [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

set_option maxHeartbeats 7500000 in
/-- Keep every true old label in the interior of a smaller
compact base and an entire compact collar across its artificial
rim. Every visible closed weak graph point on the collar still
belongs to the same exact original open label buffer. The graph,
ambient projection, short fibers and the old first clock are
unchanged. -/
theorem ActualS1RawCatalogueWithOriginalOpenLabelBuffer.actual_same_original_buffer_carries_nested_compact_transverse_cores_with_a_true_weak_collar
    {H : ClassificationInput (M:=M) (S:=S)} {x : H.cutInExterior}
    {sides : ActualS1RetainedOriginalSides H x.val} {C : Set (ActualS1OriginalLabel H)}
    (B : ActualS1RawCatalogueWithOriginalOpenLabelBuffer H x sides C)
    (CC : IsCompact C) (CN : C.Nonempty) :
    let G := B.catalogue.data.core
    let T := actualS1ShortLocalFlowSetoid G.U G.φ G.r G.T
    let p : G.U→Quotient T := Quotient.mk T
    let E := (Subtype.val : G.Q→M) ⁻¹' G.D₀
    let D := p '' (Subtype.val ⁻¹' E)
    let Y : Set (Quotient T) := G.W∩closure D
    ∃ (L L' N : Set (Quotient T)),IsCompact L∧IsCompact L'∧IsOpen N∧
      (∀ z : G.labels,z.val∈C→p (G.i z)∈interior L)∧
      L⊆interior L'∧L'⊆interior G.W∩N∧
      (∀ q : Y,q.val∈N↔(G.Γ q).val∈B.buffer) := by
  classical
  intro G T p E D Y
  let _ : T2Space (Quotient T) := G.baseT2
  let A : Set Y := ((Subtype.val : G.U→G.Q)∘G.Γ) ⁻¹' B.buffer
  have AO : IsOpen A := B.buffer_open.preimage (continuous_subtype_val.comp G.ΓE.continuous)
  obtain ⟨N,NO,NR⟩ := Topology.IsEmbedding.subtypeVal.isInducing.isOpen_iff.mp AO
  have read (q : Y) : q.val∈N↔(G.Γ q).val∈B.buffer := by
    change q∈(Subtype.val : Y→Quotient T) ⁻¹' N↔q∈A
    rw [←NR]
  let l (z : C) : G.labels := ⟨z.val,G.labelRetainsOldCut z.property⟩
  let d (z : C) := p (G.i (l z))
  let K : Set (Quotient T) := range d
  let _ : CompactSpace C := isCompact_iff_compactSpace.mp CC
  have KC : IsCompact K :=
    isCompact_range (G.quo.continuous.comp (G.labelEmbedding.continuous.comp
      (continuous_subtype_val.subtype_mk _)))
  have KN : K.Nonempty := by
    obtain ⟨z,Z⟩ := CN
    exact ⟨d ⟨z,Z⟩,mem_range_self _⟩
  obtain ⟨e,_,rooms⟩ := B.catalogue.atlas
  have index (z : C) : ∃ q : Y,q.val=d z∧(G.Γ q).val∈B.buffer := by
    obtain ⟨q,eq⟩ : G.i (l z)∈range G.Γ := G.labelGraph ▸ mem_range_self (l z)
    refine ⟨q,(G.Γp q).symm.trans (congrArg p eq),?_⟩
    have jC : (G.J (l z)).val∈C := by
      rw [G.J_is_label]
      exact z.property
    have LZ : (G.i (l z)).val∈B.buffer :=
      B.all_retained ⟨G.J (l z),jC,(G.copied (l z)).symm⟩
    exact eq.symm ▸ LZ
  have inN : K⊆interior G.W∩N := by
    rintro _ ⟨z,rfl⟩
    obtain ⟨q,eq,Q⟩ := index z
    exact ⟨G.oldNotRim (l z) z.property,eq ▸ (read q).mpr Q⟩
  have charts : K⊆⋃ i,(e i).source := by
    rintro _ ⟨z,rfl⟩
    obtain ⟨q,eq,_⟩ := index z
    obtain ⟨i,_,V,_,vq,VW,WE,_,_⟩ := rooms q
    exact mem_iUnion.mpr ⟨i,eq ▸ WE (VW vq)⟩
  obtain ⟨L,L',LC,LC',contain,layers,stay⟩ :=
    actualS1_two_true_nested_compact_short_cores_inside_any_open_native_buffer
      e K (interior G.W∩N) KC KN (isOpen_interior.inter NO) inN charts
  refine ⟨L,L',N,LC,LC',NO,?_,layers,stay,read⟩
  intro z Z
  exact contain ⟨⟨z.val,Z⟩,rfl⟩
end
end EMClassification
#print axioms EMClassification.ActualS1RawCatalogueWithOriginalOpenLabelBuffer.actual_same_original_buffer_carries_nested_compact_transverse_cores_with_a_true_weak_collar
