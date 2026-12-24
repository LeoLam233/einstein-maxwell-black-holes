import TOD4_TOD5_S1_ACTUAL_THE_SAME_RAW_SECTION_AND_SIGNED_SECOND_CLOCK_RETAIN_THE_TRUE_AMBIENT_SOURCE_OF_EVERY_WRITER_R2
import TOD4_TOD5_S1_ACTUAL_THE_TRUE_NESTED_CORE_REUSES_THE_EXACT_NATIVE_INVERSE_CATALOGUE_WITH_NO_SECOND_ATLAS_R4
import TOD4_TOD5_S1_ACTUAL_THE_LARGER_TRUE_COMPACT_BASE_ALONE_SUFFICES_TO_SHRINK_TO_A_COLLAR_OF_THE_SAME_SECOND_CLOCK
namespace EMClassification
open Set Function Filter Topology Tod4
open scoped Topology ContDiff Manifold
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace SpaceTimeModel M] [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

set_option maxHeartbeats 11000000 in
/-- Choose the signed clock only on the already selected small
actual original core. Shrink the larger compact collar using
that clock's own open domain. Thus each retained visible contact
over the new collar has the same clock, the original physical
chart of the clock, and the same first-clock native room as
before the shrink. -/
theorem ActualS1RawCatalogueWithOriginalOpenLabelBuffer.actual_same_trimmed_original_section_has_its_own_clock_on_a_true_compact_collared_smoothing_domain
    {H : ClassificationInput (M:=M) (S:=S)} {x : H.cutInExterior}
    {sides : ActualS1RetainedOriginalSides H x.val} {R s : ℝ}
    (B : ActualS1RawCatalogueWithOriginalOpenLabelBuffer H x sides (H.actualS1SelectedTruncatedOldClosure x R)) :
    let G := B.catalogue.data.core
    let T := actualS1ShortLocalFlowSetoid G.U G.φ G.r G.T
    let p : G.U→Quotient T := Quotient.mk T
    let D := p '' (Subtype.val ⁻¹' ((Subtype.val : G.Q→M) ⁻¹' G.D₀))
    ∀ (L L' : Set (Quotient T)) (LC : IsCompact L) (_L'C : IsCompact L')
      (LW : L⊆G.W) (_there : L⊆interior L') (_far : L'⊆G.W)
      (old : ∀ z : G.labels,z.val∈H.actualS1SelectedTruncatedOldClosure x R→p (G.i z)∈interior L),
    let G' := (B.trimNativeCatalogue L LC LW old).catalogue.data.core
    ActualS1SameRawSecondClockWithNativeSources H x sides R s G' →
    let Z := range (fun z : G'.labels=>(G'.i z).val)
    let Tail := saturation H.flow (endTail H.selectedEnd.ι s)
    let Rm := (Subtype.val : G'.labels→ActualS1OriginalLabel H) ''
      {z : G'.labels|p (G'.i z)∈frontier L∧z.val.point∉Tail}
    let P := actualS1OriginalLabelledOldSideBand H x.val sides.past
    let F := actualS1OriginalLabelledOldSideBand H x.val sides.future
    ∃ (K : Set (Quotient T)) (UP UF : Set (ActualS1OriginalLabel H)) (τ₂ : G.Q→ℝ) (J : Finset Z)
      (A : Z→OpenPartialHomeomorph G.Q M) (m : Z→M) (U : Z→Set G.Q),
      IsCompact K∧L⊆interior K∧K⊆interior L' ∧
      IsCompact Rm ∧ IsOpen UP∧IsOpen UF∧Rm∩P⊆UP∧Rm∩F⊆UF∧
      (∀ q : (G.W∩closure D : Set (Quotient T)),q.val∈K→(G.Γ q).val∈⋃ j∈J,U j) ∧
      (∀ j∈J,IsOpen (U j) ∧ U j⊆(A j).source∧
        MapsTo (G.π∘(Subtype.val : G.Q→M)) (closure (U j)) (extChartAt STModel (m j)).source∧
        EqOn (G.π∘(Subtype.val : G.Q→M)) (A j) (A j).source) ∧
      (∀ j∈J,ContMDiffOn STModel RModel ∞ (τ₂∘(A j).symm) ((A j) '' U j))∧
      (∀ j∈J,∀ y∈U j,∀ v : SpaceTimeModel,
        let e := extChartAt STModel (m j)
        let z := e (G.π y.val)
        let g := H.actualS1AuxiliaryWrittenMetric G.V (m j)
        let g₁ := coordTensor H.g (m j)
        chartB g z v v=1→chartB g₁ z v v≤0→
          chartB g₁ z v (writtenTime G.V (m j) z)≤0→
          (1/2:ℝ)≤fderiv ℝ (τ₂∘(A j).symm∘e.symm) z v)∧
      (∀ y : G'.labels,y.val∈UF→0<τ₂ (G'.i y).val)∧
      (∀ y : G'.labels,y.val∈UP→τ₂ (G'.i y).val<0) := by
  classical
  intro G T p D L L' LC L'C LW there far old G' Clock Z Tail Rm P F
  let _ : T2Space (Quotient T) := G.baseT2
  unfold ActualS1SameRawSecondClockWithNativeSources at Clock
  obtain ⟨RmC,_,UP,UF,τ₂,J,A,m,U,PO,FO,partP,partF,cover,charts,smooth,price,pos,neg⟩ := Clock
  let X := (G.W∩closure D : Set (Quotient T))
  let O := ⋃ j∈J,U j
  have OO : IsOpen O := isOpen_biUnion (fun j J=> (charts j J).1)
  have covered (q : X) (Xq : q.val∈L) : (G.Γ q).val∈O := by
    let q' : (L∩closure D : Set (Quotient T)) := ⟨q.val,⟨Xq,q.property.2⟩⟩
    have Γ' : G'.Γ q'=G.Γ q := rfl
    obtain ⟨z,R⟩ : G'.Γ q'∈range G'.i := G'.labelGraph.symm ▸ mem_range_self q'
    have T : (G.Γ q).val∈Z :=
      ⟨z,congrArg Subtype.val (R.trans Γ')⟩
    exact cover T
  obtain ⟨K,KC,LK,KL',reach⟩ :=
    actualS1_a_genuine_larger_compact_core_pays_a_further_collar_on_which_the_same_second_clock_is_defined
      D G.W L L' LC L'C there far (fun q : X=>(G.Γ q).val)
      (continuous_subtype_val.comp G.ΓE.continuous) O OO covered
  exact ⟨K,UP,UF,τ₂,J,A,m,U,KC,LK,KL',RmC,PO,FO,partP,partF,reach,charts,smooth,price,pos,neg⟩

end
end EMClassification
#print axioms EMClassification.ActualS1RawCatalogueWithOriginalOpenLabelBuffer.actual_same_trimmed_original_section_has_its_own_clock_on_a_true_compact_collared_smoothing_domain
