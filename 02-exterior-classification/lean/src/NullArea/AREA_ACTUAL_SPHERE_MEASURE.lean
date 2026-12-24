import NULL_AREA_ACTUAL_SPHERE_MEASURE_RECHART_R4
import NULL_AREA_ACTUAL_LORENTZ_MEASURE_R3
import NULL_AREA_SPHERE_DENSITY_CONT_R4
import NULL_AREA_COMPACT_CHART_MASS_R3

open Set Filter Function MeasureTheory
open scoped Topology Manifold ContDiff ENNReal
namespace EMClassification
noncomputable section

local instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2+1) :=
  ⟨finrank_euclideanSpace_fin⟩

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

namespace ClassificationInput
variable (H : ClassificationInput (M:=M) (S:=S)) {R : ℝ}

def actualSphereLocalArea (R : ℝ) (a : ActualEndUnitSphere) : Measure ActualEndUnitSphere :=
  nullAreaWrittenChartMeasure (nullAreaRealExtOpenChart a : OpenPartialHomeomorph ActualEndUnitSphere LabelPlane)
    a volume (H.raySphereDensity (R:=R) a 0)

theorem actualSphereLocalArea_compat (hs : H.GoodSphere R) (a b : ActualEndUnitSphere) :
    (H.actualSphereLocalArea R a).restrict ((extChartAt LabelPlaneModel a).source ∩
      (extChartAt LabelPlaneModel b).source) =
    (H.actualSphereLocalArea R b).restrict ((extChartAt LabelPlaneModel a).source ∩
      (extChartAt LabelPlaneModel b).source) := by
  apply nullArea_written_overlap_measure
    (nullAreaRealExtOpenChart a : OpenPartialHomeomorph ActualEndUnitSphere LabelPlane)
    (nullAreaRealExtOpenChart b : OpenPartialHomeomorph ActualEndUnitSphere LabelPlane)
    a b volume (H.raySphereDensity (R:=R) a 0) (H.raySphereDensity (R:=R) b 0)
    (labelRechart a b) (fderiv ℝ (labelRechart a b))
  · intro y hy
    exact (labelRechart_jet a b y hy.1 hy.2).1
  · intro y hy
    exact ((labelRechart_jet a b y hy.1 hy.2).2.1.differentiableAt (by decide)).hasFDerivAt
  · intro y hy
    exact H.raySphereDensity_rechart hs a b y 0 hy.1 hy.2

/-- The original compact cross-section carries the finite induced
area measure, independent of the stationary time at which it is read. -/
theorem actualSphereArea_exists (hs : H.GoodSphere R) (a₀ : ActualEndUnitSphere) :
    ∃ ν : Measure ActualEndUnitSphere, IsFiniteMeasure ν ∧ ∀ a : ActualEndUnitSphere,
      ν.restrict (extChartAt LabelPlaneModel a).source =
        (H.actualSphereLocalArea R a).restrict (extChartAt LabelPlaneModel a).source := by
  let _ : Nonempty ActualEndUnitSphere := ⟨a₀⟩
  let _ : CompactSpace ActualEndUnitSphere := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  let U := fun a : ActualEndUnitSphere => (extChartAt LabelPlaneModel a).source
  have hU (a : ActualEndUnitSphere) : IsOpen (U a) := isOpen_extChartAt_source a
  have hcover : univ ⊆ ⋃ a, U a := fun a _ => mem_iUnion.mpr ⟨a,mem_extChartAt_source a⟩
  obtain ⟨seq,hseq⟩ := isLindelof_univ.indexed_countable_subcover U hU hcover
  obtain ⟨ν,hν⟩ := nullArea_measure_glue_atlas U (H.actualSphereLocalArea R)
    (fun a => (hU a).measurableSet) seq hseq (H.actualSphereLocalArea_compat hs)
  have hloc : IsLocallyFiniteMeasure ν := by
    constructor
    intro a
    let e : OpenPartialHomeomorph ActualEndUnitSphere LabelPlane := nullAreaRealExtOpenChart a
    obtain ⟨K,hK,hint,hsub⟩ := exists_compact_subset e.open_source (mem_extChartAt_source a)
    have hKmeas := hK.isClosed.measurableSet
    have hre := congrArg (fun μ : Measure ActualEndUnitSphere => μ K) (hν a)
    have hSU : K ⊆ U a := hsub
    rw [Measure.restrict_apply hKmeas,Measure.restrict_apply hKmeas,inter_eq_self_of_subset_left hSU] at hre
    refine ⟨K,mem_interior_iff_mem_nhds.mp hint,?_⟩
    rw [hre]
    exact nullArea_written_chart_compact_lt_top e a volume (H.raySphereDensity (R:=R) a 0)
      hK hsub (fun _ hz => (H.raySphereDensity_continuousAt hs.far a 0 hz).continuousWithinAt)
  let _ := hloc
  exact ⟨ν,⟨isCompact_univ.measure_lt_top⟩,hν⟩

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualSphereLocalArea_compat
#print axioms EMClassification.ClassificationInput.actualSphereArea_exists
