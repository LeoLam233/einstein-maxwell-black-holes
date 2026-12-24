import TOD4_TOD5_S1_ACTUAL_THE_GENUINE_TRUNCATED_WEAK_GRAPH_FRONTIER_PAYS_COMPACT_ARTIFICIAL_RIM_AND_TRUE_SIGN_BANDS_WITHOUT_EXTENDING_ITS_PROJECTION
import TOD4_TOD5_S1_ACTUAL_THE_FIRST_COPIED_PHYSICAL_WIDTH_AND_REAL_ARTIFICIAL_RIM_PAY_THE_SECOND_SIGNED_CLOCK

namespace EMClassification
open Set Filter Function Topology Tod4
open scoped Topology Manifold ContDiff
noncomputable section
variable {M S Y : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [TopologicalSpace Y]
  [ChartedSpace SpaceTimeModel M] [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S] [MeasurableSpace M] [BorelSpace M]

set_option maxHeartbeats 3500000 in
/-- The compact label graph is first constructed in the real short
source. Its own restricted quotient and the genuinely open old end
collar pay the compact artificial rim automatically. The first
physical width then produces the second temporal clock on the same
weak graph with the correct signs. The rim, neighborhood and global
quotient extension are not extra input. -/
theorem ClassificationInput.actualS1_the_compact_graph_in_the_actual_short_source_pays_its_own_artificial_rim_and_second_temporal_clock
    (H : ClassificationInput (M:=M) (S:=S)) (core : H.OriginalMarkedCofinalCore)
    (x : H.cutInExterior) (S₀ : ActualS1RetainedOriginalSides H x.val)
    (Q : Set M) (Qo : IsOpen Q) (π : M→M) (πC : ContinuousOn π Q)
    (V : (z : M)→TVec z)
    (VS : ∀ p z,z∈(extChartAt STModel p).target→ContDiffAt ℝ ∞ (writtenTime V p) z)
    (width : ActualS1FirstThickeningPhysicalWidth H Q π V) :
    let L := ActualS1OriginalLabel H
    ∃ r₀>H.R,∀ r≥r₀,∀ s>H.R,s<r →
      let K := H.actualS1SelectedTruncatedOldClosure x r
      let T := saturation H.flow (endTail H.selectedEnd.ι s)
      ∀ (A : Set Y) (G : Set L) (_GC : IsCompact G)
        (_GS : G⊆actualS1OriginalLabelledWeakSupport H x.val S₀)
        (U : Set Q) (j : G→U) (_JE : IsClosedEmbedding j)
        (p : U→Y) (_PC : Continuous p)
        (_anchor : ∀ z : G,z.val∈K→p (j z)∈interior A)
        (_read : ∀ z : G,π (j z).val.val=z.val.point)
        (_inverse : ∀ z : G,∃ e : OpenPartialHomeomorph Q M,(j z).val∈e.source∧
          EqOn (π∘(Subtype.val : Q→M)) e e.source),
        let i (z : G) := (j z).val
        let Γ := range i
        let R := (Subtype.val : G→L) '' {z : G|p (j z)∈frontier A∧z.val.point∉T}
        let P := actualS1OriginalLabelledOldSideBand H x.val S₀.past
        let F := actualS1OriginalLabelledOldSideBand H x.val S₀.future
        IsCompact R∧R⊆(closure (actualS1OriginalInteriorLabels H (H.cutComponent x.val)))ᶜ ∧
        ∃ (UP UF : Set L) (τ : Q→ℝ) (J : Finset Γ)
          (E : Γ→OpenPartialHomeomorph Q M) (p : Γ→M) (U : Γ→Set Q),
          IsOpen UP∧IsOpen UF∧R∩P⊆UP∧R∩F⊆UF∧Γ⊆⋃ j∈J,U j ∧
          (∀ j∈J,IsOpen (U j)∧U j⊆(E j).source∧EqOn (π∘(Subtype.val : Q→M)) (E j) (E j).source) ∧
          (∀ j∈J,ContMDiffOn STModel 𝓘(ℝ,ℝ) ∞ (τ∘(E j).symm) ((E j) '' U j)) ∧
          (∀ j∈J,∀ y∈U j,∀ v : SpaceTimeModel,
            let e := extChartAt STModel (p j)
            let z := e (π y.val)
            let g := H.actualS1AuxiliaryWrittenMetric V (p j)
            let g₁ := coordTensor H.g (p j)
            chartB g z v v=1 → chartB g₁ z v v≤0 →
            chartB g₁ z v (writtenTime V (p j) z)≤0 →
            (1/2:ℝ)≤fderiv ℝ (τ∘(E j).symm∘e.symm) z v) ∧
          (∀ y : G,y.val∈UF→0<τ (i y))∧(∀ y : G,y.val∈UP→τ (i y)<0) := by
  intro L
  obtain ⟨r₀,rH,rim⟩ :=
    H.actualS1_true_compact_weak_graph_owns_the_artificial_rim_and_both_sign_bands_using_its_projection_only_on_its_graph
      (Y:=Y) core x S₀
  refine ⟨r₀,rH,?_⟩
  intro r rr s ss sr K T A G GC GS U j JE p PC anchor read inverse i Γ R P F
  obtain ⟨_,RC,RG,miss,_⟩ := rim r rr s ss sr A G GC (p∘j) (PC.comp JE.continuous) anchor
  let _ : CompactSpace G := isCompact_iff_compactSpace.mp GC
  have ic : Continuous i := continuous_subtype_val.comp JE.continuous
  have ii : Injective i := Subtype.val_injective.comp JE.isEmbedding.injective
  have iE : IsClosedEmbedding i := ic.isClosedEmbedding ii
  have inv (q : Q) (Qh : q∈Γ) :
      ∃ e : OpenPartialHomeomorph Q M,q∈e.source∧EqOn (π∘(Subtype.val : Q→M)) e e.source := by
    obtain ⟨z,rfl⟩ := Qh
    exact inverse z
  refine ⟨RC,miss,?_⟩
  exact H.actualS1_first_copied_width_and_true_compact_artificial_labelled_rim_construct_the_second_strictly_temporal_signed_clock
    x S₀ Q Qo π πC V VS width G R GC RC RG GS miss i iE read inv

end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualS1_the_compact_graph_in_the_actual_short_source_pays_its_own_artificial_rim_and_second_temporal_clock
