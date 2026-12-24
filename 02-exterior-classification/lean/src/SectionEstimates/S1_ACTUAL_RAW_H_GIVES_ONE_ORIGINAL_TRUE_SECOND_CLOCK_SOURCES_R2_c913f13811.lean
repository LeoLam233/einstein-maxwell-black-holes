import TOD4_TOD5_S1_ACTUAL_THE_SAME_RAW_ORIGINAL_BUFFER_HAS_TWO_NESTED_COMPACT_NATIVE_CORES_WITH_A_REAL_COLLAR_R3
import TOD4_TOD5_S1_ACTUAL_THE_TRUE_NESTED_CORE_REUSES_THE_EXACT_NATIVE_INVERSE_CATALOGUE_WITH_NO_SECOND_ATLAS_R4
import TOD4_TOD5_S1_ACTUAL_THE_SAME_RAW_SECTION_AND_SIGNED_SECOND_CLOCK_RETAIN_THE_TRUE_AMBIENT_SOURCE_OF_EVERY_WRITER_R2
namespace EMClassification
open Set Function Filter Topology Tod4
open scoped Topology ContDiff Manifold
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace SpaceTimeModel M] [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S] [MeasurableSpace M] [BorelSpace M]

set_option maxHeartbeats 9500000 in
/-- Construct the smaller artificial rim *before* choosing the
second temporal clock. Across this actual rim one uses a larger
compact collar of the very same original weak graph and charts.
Any visible point of that collar has the exact original label
buffer. -/
theorem ClassificationInput.actualS1_raw_original_retained_cut_gives_one_true_extended_weak_graph_across_its_clocked_artificial_rim_with_native_sources
    (H : ClassificationInput (M:=M) (S:=S)) (x : H.cutInExterior)
    (sides : ActualS1RetainedOriginalSides H x.val)
    (original : ∃ (c : Fin H.endCount→ℝ) (K : Set M),IsCompact K∧
      (∀ i,(H.finiteEnds i).R₀<c i)∧
      closure (range H.cut.inclusion)=K∪⋃ i,endTail (H.finiteEnds i).ι (c i)∧
      Disjoint K (⋃ i,endTail (H.finiteEnds i).ι (c i))) :
    ∃ R₀>H.R,∀ R≥R₀,
      let C := H.actualS1SelectedTruncatedOldClosure x R
      ∃ B : ActualS1RawCatalogueWithOriginalOpenLabelBuffer H x sides C,
        let G := B.catalogue.data.core
        let T := actualS1ShortLocalFlowSetoid G.U G.φ G.r G.T
        let p : G.U→Quotient T := Quotient.mk T
        let D := p '' (Subtype.val ⁻¹' ((Subtype.val : G.Q→M) ⁻¹' G.D₀))
        ∃ (L L' : Set (Quotient T))
          (LC : IsCompact L) (LW : L⊆G.W)
          (old : ∀ z : G.labels,z.val∈C→p (G.i z)∈interior L),
          IsCompact L' ∧ L⊆interior L' ∧ L'⊆interior G.W ∧
          (∀ q : (G.W∩closure D : Set (Quotient T)),q.val∈L'→(G.Γ q).val∈B.buffer) ∧
          ∀ s>H.R,s<R→ActualS1SameRawSecondClockWithNativeSources H x sides R s
            (B.trimNativeCatalogue L LC LW old).catalogue.data.core := by
  classical
  have core : H.OriginalMarkedCofinalCore :=
    (H.original_marked_cofinal_core_iff_exact_disjoint_cover).mpr original
  obtain ⟨R₁,R₁H,build⟩ := H.actualS1_raw_compact_old_cut_owns_one_exact_label_buffer_with_its_actual_weak_graph_and_every_true_native_inverse
    x sides original
  obtain ⟨R₂,_,clocks⟩ := H.actualS1_every_given_raw_compact_weak_graph_at_each_adequate_radius_pays_its_own_second_clock_with_native_sources
    x sides core
  obtain ⟨R₃,_,far⟩ := H.actualS1_true_far_truncations_retain_the_same_labelled_old_cut_closure_off_the_closed_tail core x
  refine ⟨max (max R₁ R₂) R₃,R₁H.trans_le ((le_max_left _ _).trans (le_max_left _ _)),?_⟩
  intro R RR C
  have R₁R : R₁≤R := (le_max_left _ _).trans ((le_max_left _ _).trans RR)
  have R₂R : R₂≤R := (le_max_right _ _).trans ((le_max_left _ _).trans RR)
  have R₃R : R₃≤R := (le_max_right _ _).trans RR
  have CC : IsCompact C := (far R R₃R).1
  obtain ⟨B⟩ := build R R₁R
  refine ⟨B,?_⟩
  intro G T p D
  by_cases CN : C.Nonempty
  · obtain ⟨L,L',N,LC,LC',_,old,collar,stay,read⟩ :=
      B.actual_same_original_buffer_carries_nested_compact_transverse_cores_with_a_true_weak_collar CC CN
    have LW : L⊆G.W := fun y yl=>interior_subset ((stay (interior_subset (collar yl))).1)
    have read' (q : (G.W∩closure D : Set (Quotient T))) (Q : q.val∈L') :
        (G.Γ q).val∈B.buffer := (read q).mp (stay Q).2
    exact ⟨L,L',LC,LW,old,LC',collar,fun y yl=>(stay yl).1,read',
      fun s sH sR=>clocks R R₂R s sH sR _⟩
  · have old (z : G.labels) (Z : z.val∈C) : p (G.i z)∈interior (∅ : Set (Quotient T)) :=
      (CN ⟨z.val,Z⟩).elim
    exact ⟨∅,∅,isCompact_empty,empty_subset _,old,isCompact_empty,empty_subset _,
      empty_subset _,fun _ q=>q.elim,fun s sH sR=>clocks R R₂R s sH sR _⟩
end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualS1_raw_original_retained_cut_gives_one_true_extended_weak_graph_across_its_clocked_artificial_rim_with_native_sources
