import DOC_ACTUAL_FLOWBOX_ORBIT_ATLAS_R2
import DOC_ACTUAL_FLOWBOX_SATURATED_EMBEDDING_R2
import DOC_ACTUAL_FLOWBOX_TRANSLATED_INVERSE_R2

open Set
open scoped Manifold ContDiff Topology
namespace EMClassification
variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

def ClassificationInput.actualOutsideOpen
    (H : ClassificationInput (M:=M) (S:=S)) : TopologicalSpace.Opens M :=
  ⟨H.outside,H.actualOutside_isOpen⟩

def ClassificationInput.actualOrbitProjection
    (H : ClassificationInput (M:=M) (S:=S)) (x : H.actualOutsideOpen) :
    OrbitSpace H.flow H.outside :=
  Quotient.mk (orbitSetoid H.flow H.outside) x

theorem ClassificationInput.actualOrbitProjection_smooth
    (H : ClassificationInput (M:=M) (S:=S)) :
    letI : ChartedSpace SpaceModel (OrbitSpace H.flow H.outside) := H.actualOrbitChartedSpace
    ContMDiff STModel CutModel ∞ H.actualOrbitProjection := by
  let Q := OrbitSpace H.flow H.outside
  let _ : ChartedSpace SpaceModel Q := H.actualOrbitChartedSpace
  let _ : IsManifold CutModel ((⊤ : ENat) : WithTop ENat) Q := H.actualOrbitIsManifold
  intro p
  let q : Q := H.actualOrbitProjection p
  let A := H.actualOrbitAtlasChoice q
  let D := A.slice
  let C := A.chartData
  let L := (actualFlowboxCoordinate A.coordinate).ker
  let E := H.actualFlowboxTransverseEquiv A.center A.coordinate A.nonzero
  have hq : q ∈ C.chart.source := mem_chart_source SpaceModel q
  have hp' : (show H.outside from p) ∈ range D.saturatedMap := by
    rw [C.saturatedMap_range]
    exact hq
  obtain ⟨a,ha⟩ := hp'
  let B : Set (ℝ × D.patch) := (fun b : ℝ × D.patch => b.1-a.1) ⁻¹' Ioo (-D.radius) D.radius
  let V : Set H.actualOutsideOpen := D.saturatedMap '' B
  have hB : IsOpen B := isOpen_Ioo.preimage (continuous_fst.sub continuous_const)
  have haB : a ∈ B := by
    change a.1-a.1 ∈ Ioo (-D.radius) D.radius
    rw [sub_self]
    exact ⟨neg_lt_zero.mpr D.radius_pos,D.radius_pos⟩
  have hV : IsOpen V := D.saturatedMap_isOpenMap _ hB
  have hpV : p ∈ V := ⟨a,haB,ha⟩
  obtain ⟨U,hU,u,hu,hr⟩ := D.translated_inverse_smooth a.1
  have hvU : MapsTo (Subtype.val : H.actualOutsideOpen → M) V U := by
    rintro _ ⟨b,hb,rfl⟩
    exact (hr b hb).1
  let w : H.actualOutsideOpen → SpaceModel := fun y => E (u y.val).2
  have hE : ContMDiff 𝓘(ℝ,ℝ × L) CutModel ∞ (fun a : ℝ × L => E a.2) :=
    contMDiff_iff_contDiff.mpr (E.toContinuousLinearMap.contDiff.comp contDiff_snd)
  have hval : ContMDiffOn STModel STModel ∞ (Subtype.val : H.actualOutsideOpen → M) V :=
    (contMDiff_subtype_val (I:=STModel) (U:=H.actualOutsideOpen)).contMDiffOn
  have hu₀ : ContMDiffOn STModel 𝓘(ℝ,ℝ × L) ∞ (fun y : H.actualOutsideOpen => u y.val) V :=
    hu.comp hval hvU
  have hE₀ : ContMDiffOn 𝓘(ℝ,ℝ × L) CutModel ∞ (fun a : ℝ × L => E a.2) univ :=
    hE.contMDiffOn
  have hw : ContMDiffOn STModel CutModel ∞ w V :=
    hE₀.comp hu₀ (fun y _ => show u y.val ∈ (univ : Set (ℝ × L)) from mem_univ _)
  have ht : MapsTo w V C.chart.target := by
    rintro _ ⟨b,hb,rfl⟩
    change E (u (D.saturatedMap b).val).2 ∈ C.chart.target
    rw [(hr b hb).2]
    have hsrc : Quotient.mk (orbitSetoid H.flow H.outside)
        (H.actualFlowboxZeroSlice A.center A.coordinate b.2.val) ∈ C.chart.source := by
      rw [C.source_exact]
      exact ⟨b.2,rfl⟩
    exact (C.coord_exact b.2) ▸ C.chart.map_source hsrc
  have hχ : ContMDiffOn CutModel CutModel ∞ C.chart.symm C.chart.target :=
    contMDiffOn_chart_symm (I:=CutModel) (n:=∞) (x:=q)
  have hf := hχ.comp hw ht
  have heq : H.actualOrbitProjection =ᶠ[𝓝 p] fun y => C.chart.symm (w y) := by
    filter_upwards [hV.mem_nhds hpV] with y hy
    obtain ⟨b,hb,rfl⟩ := hy
    change Quotient.mk (orbitSetoid H.flow H.outside) (D.saturatedMap b) =
      C.chart.symm (E (u (D.saturatedMap b).val).2)
    rw [(hr b hb).2]
    exact (D.saturatedMap_projection b).symm.trans (C.inverse_read b.2).symm
  exact (hf.contMDiffAt (hV.mem_nhds hpV)).congr_of_eventuallyEq heq

end EMClassification

#print axioms EMClassification.ClassificationInput.actualOrbitProjection_smooth
