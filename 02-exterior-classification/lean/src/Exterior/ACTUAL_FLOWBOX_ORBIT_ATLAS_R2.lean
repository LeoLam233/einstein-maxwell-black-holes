import DOC_ACTUAL_FLOWBOX_FIXED_SLICE_TRANSITION_R2

open Set
open scoped Manifold ContDiff
namespace EMClassification
variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

structure ActualOrbitAtlasPoint (H : ClassificationInput (M:=M) (S:=S))
    (q : OrbitSpace H.flow H.outside) where
  center : H.outside
  coordinate : Fin 4
  nonzero : actualFlowboxCoordinate coordinate (H.actualFlowboxChartVelocity center) ≠ 0
  slice : ActualOrbitSliceData H center coordinate nonzero
  chartData : ActualOrbitChartData slice
  projectsTo : Quotient.mk (orbitSetoid H.flow H.outside) center = q

theorem ClassificationInput.actualOrbitAtlasPoint_nonempty
    (H : ClassificationInput (M:=M) (S:=S)) (q : OrbitSpace H.flow H.outside) :
    Nonempty (ActualOrbitAtlasPoint H q) := by
  refine Quotient.inductionOn q ?_
  intro x
  obtain ⟨i,hi⟩ := H.actualFlowboxCoordinate_exists x
  obtain ⟨D⟩ := H.actualOrbitSliceData_nonempty x i hi
  exact ⟨⟨x,i,hi,D,D.toChartData,rfl⟩⟩

noncomputable def ClassificationInput.actualOrbitAtlasChoice
    (H : ClassificationInput (M:=M) (S:=S)) (q : OrbitSpace H.flow H.outside) :
    ActualOrbitAtlasPoint H q :=
  Classical.choice (H.actualOrbitAtlasPoint_nonempty q)

noncomputable def ClassificationInput.actualOrbitPreferredChart
    (H : ClassificationInput (M:=M) (S:=S)) (q : OrbitSpace H.flow H.outside) :
    OpenPartialHomeomorph (OrbitSpace H.flow H.outside) SpaceModel :=
  (H.actualOrbitAtlasChoice q).chartData.chart

@[instance_reducible] noncomputable def ClassificationInput.actualOrbitChartedSpace
    (H : ClassificationInput (M:=M) (S:=S)) :
    ChartedSpace SpaceModel (OrbitSpace H.flow H.outside) where
  atlas := range H.actualOrbitPreferredChart
  chartAt := H.actualOrbitPreferredChart
  mem_chart_source q := by
    let d := H.actualOrbitAtlasChoice q
    have hm : Quotient.mk (orbitSetoid H.flow H.outside) d.center ∈
        (H.actualOrbitPreferredChart q).source := d.chartData.center_mem
    rwa [d.projectsTo] at hm
  chart_mem_atlas q := ⟨q,rfl⟩

theorem ClassificationInput.actualOrbitIsManifold
    (H : ClassificationInput (M:=M) (S:=S)) :
    letI : ChartedSpace SpaceModel (OrbitSpace H.flow H.outside) := H.actualOrbitChartedSpace
    IsManifold CutModel ((⊤ : ENat) : WithTop ENat) (OrbitSpace H.flow H.outside) := by
  let Q := OrbitSpace H.flow H.outside
  let _ : ChartedSpace SpaceModel Q := H.actualOrbitChartedSpace
  apply isManifold_of_contDiffOn CutModel ∞ Q
  intro e e' he he'
  change e ∈ range H.actualOrbitPreferredChart at he
  change e' ∈ range H.actualOrbitPreferredChart at he'
  obtain ⟨q,rfl⟩ := he
  obtain ⟨q',rfl⟩ := he'
  have hs := (H.actualOrbitAtlasChoice q).chartData.transition_smooth
    (H.actualOrbitAtlasChoice q').chartData
  simpa [CutModel,ClassificationInput.actualOrbitPreferredChart] using hs

theorem ClassificationInput.actualOrbitHausdorffSecondCountableSmooth
    (H : ClassificationInput (M:=M) (S:=S)) :
    letI : ChartedSpace SpaceModel (OrbitSpace H.flow H.outside) := H.actualOrbitChartedSpace
    T2Space (OrbitSpace H.flow H.outside) ∧ SecondCountableTopology (OrbitSpace H.flow H.outside) ∧
      IsManifold CutModel ((⊤ : ENat) : WithTop ENat) (OrbitSpace H.flow H.outside) :=
  ⟨H.actualOutsideOrbitT2,H.actualOutsideOrbitSecondCountable,H.actualOrbitIsManifold⟩

end EMClassification

#print axioms EMClassification.ClassificationInput.actualOrbitChartedSpace
#print axioms EMClassification.ClassificationInput.actualOrbitIsManifold
#print axioms EMClassification.ClassificationInput.actualOrbitHausdorffSecondCountableSmooth
