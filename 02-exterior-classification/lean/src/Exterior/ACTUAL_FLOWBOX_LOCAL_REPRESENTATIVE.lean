import DOC_ACTUAL_FLOWBOX_ORBIT_PROJECTION_R2

open Set
open scoped Manifold ContDiff
namespace EMClassification
variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

theorem ClassificationInput.actualOrbitLocalRepresentative
    (H : ClassificationInput (M:=M) (S:=S)) (q₀ : OrbitSpace H.flow H.outside) :
    letI : ChartedSpace SpaceModel (OrbitSpace H.flow H.outside) := H.actualOrbitChartedSpace
    ∃ U : TopologicalSpace.Opens (OrbitSpace H.flow H.outside), q₀ ∈ U ∧
      ∃ l : U → H.actualOutsideOpen, ContMDiff CutModel STModel ∞ l ∧
        ∀ q : U, H.actualOrbitProjection (l q) = q.val := by
  let Q := OrbitSpace H.flow H.outside
  let _ : ChartedSpace SpaceModel Q := H.actualOrbitChartedSpace
  let _ : IsManifold CutModel ((⊤ : ENat) : WithTop ENat) Q := H.actualOrbitIsManifold
  let A := H.actualOrbitAtlasChoice q₀
  let D := A.slice
  let C := A.chartData
  let U : TopologicalSpace.Opens Q := ⟨C.chart.source,C.chart.open_source⟩
  let L := (actualFlowboxCoordinate A.coordinate).ker
  let E := H.actualFlowboxTransverseEquiv A.center A.coordinate A.nonzero
  let e := extChartAt STModel A.center.val
  let w : U → L := fun q => E.symm (C.chart q.val)
  let B : SpaceModel → SpaceTimeModel := fun z => e A.center.val + (E.symm z : SpaceTimeModel)
  let a : U → SpaceTimeModel := fun q => B (C.chart q.val)
  let Z := H.actualFlowboxZeroSlice A.center A.coordinate
  let π := Quotient.mk (orbitSetoid H.flow H.outside)
  have hslice (q : U) : w q ∈ D.patch ∧ π (Z (w q)) = q.val := by
    have hq : q.val ∈ C.chart.source := q.property
    rw [C.source_exact] at hq
    obtain ⟨v,hv⟩ := hq
    change π (Z v.val) = q.val at hv
    have h := C.coord_exact v
    change C.chart (π (Z v.val)) = E v.val at h
    have hw : w q = v.val := by
      change E.symm (C.chart q.val) = v.val
      rw [← hv,h,E.symm_apply_apply]
    rw [hw]
    exact ⟨v.property,hv⟩
  have h0 : (0 : ℝ) ∈ Ioo (-D.radius) D.radius := ⟨neg_lt_zero.mpr D.radius_pos,D.radius_pos⟩
  have ha (q : U) : a q ∈ e.target ∧ e.symm (a q) ∈ H.outside := by
    have hb := D.physicalBox 0 h0 (w q) (hslice q).1
    exact ⟨hb.2.1,hb.2.2.2.1⟩
  let l : U → H.actualOutsideOpen := fun q => ⟨e.symm (a q),(ha q).2⟩
  have hchart : ContMDiffOn CutModel CutModel ∞ C.chart C.chart.source := by
    change ContMDiffOn CutModel CutModel ∞ (chartAt SpaceModel q₀) (chartAt SpaceModel q₀).source
    exact contMDiffOn_chart (I:=CutModel) (x:=q₀)
  have hχ : ContMDiff CutModel CutModel ∞ (fun q : U => C.chart q.val) :=
    hchart.comp_contMDiff (contMDiff_subtype_val (I:=CutModel) (U:=U)) (fun q => q.property)
  have hB : ContDiff ℝ ∞ B := contDiff_const.add (L.subtypeL.comp E.symm.toContinuousLinearMap).contDiff
  have haSmooth : ContMDiff CutModel 𝓘(ℝ,SpaceTimeModel) ∞ a :=
    (contMDiff_iff_contDiff.mpr hB).comp hχ
  have hi : ContMDiffOn 𝓘(ℝ,SpaceTimeModel) STModel ∞ e.symm e.target :=
    contMDiffOn_extChartAt_symm A.center.val
  refine ⟨U,mem_chart_source SpaceModel q₀,l,?_,?_⟩
  · apply (ContMDiff.subtypeVal_comp_iff H.actualOutsideOpen l).mp
    exact hi.comp_contMDiff haSmooth (fun q => (ha q).1)
  · intro q
    have hl : Z (w q) = l q := Subtype.ext (D.readback (w q) (hslice q).1)
    change π (l q) = q.val
    rw [← hl]
    exact (hslice q).2

end EMClassification

#print axioms EMClassification.ClassificationInput.actualOrbitLocalRepresentative
