import NULL_AREA_ACTUAL_VOLUME_RECHART_R5
import NULL_AREA_WRITTEN_OVERLAP_MEASURE_R2
import NULL_AREA_MEASURE_ATLAS

open Set Filter Function MeasureTheory
open scoped Topology Manifold
namespace EMClassification
noncomputable section

def nullAreaRealExtOpenChart {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace X] [ChartedSpace E X] (x : X) : OpenPartialHomeomorph X E where
  toPartialEquiv := extChartAt 𝓘(ℝ,E) x
  open_source := isOpen_extChartAt_source x
  open_target := isOpen_extChartAt_target x
  continuousOn_toFun := continuousOn_extChartAt x
  continuousOn_invFun := continuousOn_extChartAt_symm x

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
  [MeasurableSpace M] [BorelSpace M]

namespace ClassificationInput

variable (H : ClassificationInput (M:=M) (S:=S))

def actualLorentzChartVolume (p : M) : Measure M :=
  nullAreaWrittenChartMeasure (nullAreaRealExtOpenChart p : OpenPartialHomeomorph M SpaceTimeModel) p volume (chartVolumeDensity (coordTensor H.g p))

theorem actualLorentzChartVolume_compat (p q : M) :
    (H.actualLorentzChartVolume p).restrict ((extChartAt STModel p).source ∩
      (extChartAt STModel q).source) =
    (H.actualLorentzChartVolume q).restrict ((extChartAt STModel p).source ∩
      (extChartAt STModel q).source) := by
  apply nullArea_written_overlap_measure (nullAreaRealExtOpenChart p : OpenPartialHomeomorph M SpaceTimeModel)
    (nullAreaRealExtOpenChart q : OpenPartialHomeomorph M SpaceTimeModel) p q volume
    (chartVolumeDensity (coordTensor H.g p)) (chartVolumeDensity (coordTensor H.g q))
    (H.rechart p q) (fderiv ℝ (H.rechart p q))
  · intro x hx
    exact H.rechart_val hx.1 q
  · intro x hx
    exact ((H.rechart_iso hx.1 hx.2).smooth.differentiableAt (by decide)).hasFDerivAt
  · intro x hx
    change chartVolumeDensity (coordTensor H.g p) (extChartAt STModel p x) =
      |(fderiv ℝ (H.rechart p q) (extChartAt STModel p x)).det| *
        chartVolumeDensity (coordTensor H.g q) (extChartAt STModel q x)
    have hh := H.chartVolume_rechart hx.1 hx.2
    simpa only [H.rechart_val hx.1 q] using hh

/-- The original actual metric defines an unsigned spacetime measure
whose restriction to every physical chart has the written Lorentz
density. This uses the actual atlas, not a new measure datum. -/
theorem actualLorentzVolume_exists :
    ∃ μ : Measure M, ∀ p : M,
      μ.restrict (extChartAt STModel p).source =
        (H.actualLorentzChartVolume p).restrict (extChartAt STModel p).source := by
  let _ : Nonempty M := ⟨H.selectedEnd.ι 0⟩
  let _ : SecondCountableTopology M := H.secondCountable
  let U := fun p : M => (extChartAt STModel p).source
  have hu (p : M) : IsOpen (U p) := isOpen_extChartAt_source p
  have hcover : univ ⊆ ⋃ p, U p :=
    fun p _ => mem_iUnion.mpr ⟨p,mem_extChartAt_source p⟩
  obtain ⟨seq,hseq⟩ := isLindelof_univ.indexed_countable_subcover U hu hcover
  exact nullArea_measure_glue_atlas U H.actualLorentzChartVolume
    (fun p => (hu p).measurableSet) seq hseq H.actualLorentzChartVolume_compat

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualLorentzChartVolume_compat
#print axioms EMClassification.ClassificationInput.actualLorentzVolume_exists
