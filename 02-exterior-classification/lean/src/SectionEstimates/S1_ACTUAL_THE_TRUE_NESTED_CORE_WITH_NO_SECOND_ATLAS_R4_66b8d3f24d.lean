import TOD4_TOD5_S1_ACTUAL_THE_RAW_GAMMA_WITH_ITS_TRUE_INVERSE_CATALOGUE_ALSO_OWNS_THE_EXACT_OPEN_OLD_LABEL_BUFFER_R2
import TOD4_TOD5_S1_ACTUAL_RESTRICTING_THE_TRUE_WEAK_GRAPH_TO_A_NESTED_COMPACT_CORE_RETAINS_ITS_EXACT_ORIGINAL_LABELS_R4
namespace EMClassification
open Set Function Filter Topology Tod4
open scoped Topology ContDiff Manifold
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace SpaceTimeModel M] [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S] [MeasurableSpace M] [BorelSpace M]

set_option maxHeartbeats 8000000 in
/-- Restricting the compact core retains the written room,
its native inverse map, original-copy projection and first
clock verbatim, including for points at the new artificial
rim. Only the compact base and its original labels shrink. -/
def ActualS1RawCatalogueWithOriginalOpenLabelBuffer.trimNativeCatalogue
    {H : ClassificationInput (M:=M) (S:=S)} {x : H.cutInExterior}
    {sides : ActualS1RetainedOriginalSides H x.val} {C : Set (ActualS1OriginalLabel H)}
    (B : ActualS1RawCatalogueWithOriginalOpenLabelBuffer H x sides C)
    (L : Set (Quotient (actualS1ShortLocalFlowSetoid B.catalogue.data.core.U
      B.catalogue.data.core.φ B.catalogue.data.core.r B.catalogue.data.core.T)))
    (LC : IsCompact L) (LW : L⊆B.catalogue.data.core.W)
    (old : ∀ z : B.catalogue.data.core.labels,z.val∈C→Quotient.mk
      (actualS1ShortLocalFlowSetoid B.catalogue.data.core.U B.catalogue.data.core.φ
        B.catalogue.data.core.r B.catalogue.data.core.T)
      (B.catalogue.data.core.i z)∈interior L) :
    ActualS1RawCatalogueWithOriginalOpenLabelBuffer H x sides C := by
  let G := B.catalogue.data.core
  let T := actualS1ShortLocalFlowSetoid G.U G.φ G.r G.T
  let p : G.U→Quotient T := Quotient.mk T
  let D := p '' (Subtype.val ⁻¹' ((Subtype.val : G.Q→M) ⁻¹' G.D₀))
  let j : (L∩closure D : Set (Quotient T))→(G.W∩closure D : Set (Quotient T)) :=
    fun y=>⟨y.val,⟨LW y.property.1,y.property.2⟩⟩
  let G' := G.trimToNativeCore L LC LW old
  let data : ActualS1RawCompactGraphWithExactWrittenGerms H x sides C :=
    ⟨G',B.catalogue.data.τ,B.catalogue.data.τ_read,by
      intro _ _ _ _ _ _ _ q
      obtain ⟨e,W,N,NO,qN,NW,P,A⟩ := B.catalogue.data.germs (j q)
      exact ⟨e,W,N,NO,qN,NW,P,fun y Y=>A (j y) Y⟩⟩
  let cat : ActualS1RawCompactGraphWithItsOwnSmoothInverseCatalogue H x sides C :=
    ⟨data,B.catalogue.openSource,by
      intro _ _ _ _ _ _ _ _ _
      obtain ⟨e,trans,read⟩ := B.catalogue.atlas
      refine ⟨e,trans,?_⟩
      intro q
      obtain ⟨i,W,N,NO,qN,NW,WE,P,A⟩ := read (j q)
      exact ⟨i,W,N,NO,qN,NW,WE,P,fun y Y=>A (j y) Y⟩⟩
  exact ⟨cat,B.buffer,B.buffer_open,B.all_retained,B.physical,B.outside,B.exact_in_buffer,B.original_label_read⟩
end
end EMClassification
#print axioms EMClassification.ActualS1RawCatalogueWithOriginalOpenLabelBuffer.trimNativeCatalogue
