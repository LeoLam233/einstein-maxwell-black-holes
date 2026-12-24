import NULL_AREA_ACTUAL_LORENTZ_MEASURE_R3
import NULL_AREA_ACTUAL_VOLUME_CONT_R3
import NULL_AREA_COMPACT_CHART_MASS_R3

open Set Filter Function MeasureTheory
open scoped Topology Manifold ENNReal
namespace EMClassification
noncomputable section

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
  [MeasurableSpace M] [BorelSpace M]

namespace ClassificationInput
variable (H : ClassificationInput (M:=M) (S:=S))

def actualLorentzVolume : Measure M := Classical.choose H.actualLorentzVolume_exists

theorem actualLorentzVolume_read (p : M) :
    H.actualLorentzVolume.restrict (extChartAt STModel p).source =
      (H.actualLorentzChartVolume p).restrict (extChartAt STModel p).source :=
  Classical.choose_spec H.actualLorentzVolume_exists p

theorem actualLorentzVolume_locallyFinite :
    IsLocallyFiniteMeasure H.actualLorentzVolume := by
  let _ : T2Space M := H.hausdorff
  let _ : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace SpaceTimeModel M
  constructor
  intro p
  let e : OpenPartialHomeomorph M SpaceTimeModel := nullAreaRealExtOpenChart p
  obtain ⟨K,hK,hp,hsub⟩ := exists_compact_subset e.open_source (mem_extChartAt_source p)
  have hKmeas := hK.isClosed.measurableSet
  have hre := congrArg (fun μ : Measure M => μ K) (H.actualLorentzVolume_read p)
  have hsub' : K ⊆ (extChartAt STModel p).source := hsub
  rw [Measure.restrict_apply hKmeas,Measure.restrict_apply hKmeas,inter_eq_self_of_subset_left hsub'] at hre
  refine ⟨K,mem_interior_iff_mem_nhds.mp hp,?_⟩
  rw [hre]
  exact nullArea_written_chart_compact_lt_top e p volume (chartVolumeDensity (coordTensor H.g p))
    hK hsub (actualLorentzChartDensity_continuousOn H.g H.g_smooth p)

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualLorentzVolume_read
#print axioms EMClassification.ClassificationInput.actualLorentzVolume_locallyFinite
