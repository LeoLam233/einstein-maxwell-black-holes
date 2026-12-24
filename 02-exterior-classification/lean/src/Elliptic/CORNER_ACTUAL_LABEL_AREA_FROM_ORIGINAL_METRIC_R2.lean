import NULL_AREA_ACTUAL_SPHERE_MEASURE
import NULL_AREA_VOLUME_PULLBACK
import NULL_AREA_ACTUAL_VOLUME_STATIONARY_GLOBAL

/-! Finite area on the true compact generator-label surface.
Its measure is glued from the original two-metric. Hence the
same construction works for regular, corner and reversed
original collars without identifying their label surfaces. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Matrix
open scoped Topology ContDiff ENNReal
noncomputable section

structure ActualOriginalAngleMetricAtlas (Y : Type*) [TopologicalSpace Y] where
  chart : Y→OpenPartialHomeomorph Y LabelPlane
  centered : ∀ y,y∈(chart y).source
  metric : Y→LabelPlane→Matrix (Fin 2) (Fin 2) ℝ
  densityContinuous : ∀ p,ContinuousOn (fun y=>Real.sqrt |(metric p y).det|) (chart p).target
  overlap : ∀ p q y,y∈(chart p).target→(chart p).symm y∈(chart q).source→
    let τ := chart q ∘ (chart p).symm
    DifferentiableAt ℝ τ y ∧ metric p y=(sphereTransitionMatrix (fderiv ℝ τ y)).transpose*
      metric q (τ y)*sphereTransitionMatrix (fderiv ℝ τ y)

variable {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]

def ActualOriginalAngleMetricAtlas.realDensity (A : ActualOriginalAngleMetricAtlas Y) (p : Y)
    (y : LabelPlane) : ℝ :=
  Real.sqrt |(A.metric p y).det|

def ActualOriginalAngleMetricAtlas.localMeasure (A : ActualOriginalAngleMetricAtlas Y) (p : Y) : Measure Y :=
  nullAreaWrittenChartMeasure (A.chart p) p volume (A.realDensity p)

theorem ActualOriginalAngleMetricAtlas.same_label_local_measure_compatible
    (A : ActualOriginalAngleMetricAtlas Y) (p q : Y) :
    (A.localMeasure p).restrict ((A.chart p).source∩(A.chart q).source)=
      (A.localMeasure q).restrict ((A.chart p).source∩(A.chart q).source) := by
  let τ := A.chart q ∘ (A.chart p).symm
  apply nullArea_written_overlap_measure (A.chart p) (A.chart q) p q volume
    (A.realDensity p) (A.realDensity q) τ (fderiv ℝ τ)
  · intro y Y
    change A.chart q ((A.chart p).symm (A.chart p y))=A.chart q y
    rw [(A.chart p).left_inv Y.1]
  · intro y Y
    have r : (A.chart p).symm (A.chart p y)∈(A.chart q).source := by
      rw [(A.chart p).left_inv Y.1]; exact Y.2
    exact (A.overlap p q (A.chart p y) ((A.chart p).map_source Y.1) r).1.hasFDerivAt
  · intro y Y
    have r : (A.chart p).symm (A.chart p y)∈(A.chart q).source := by
      rw [(A.chart p).left_inv Y.1]; exact Y.2
    have E := (A.overlap p q (A.chart p y) ((A.chart p).map_source Y.1) r).2
    have re : τ (A.chart p y)=A.chart q y := by
      change A.chart q ((A.chart p).symm (A.chart p y))=A.chart q y
      rw [(A.chart p).left_inv Y.1]
    rw [←re]
    unfold ActualOriginalAngleMetricAtlas.realDensity
    rw [E,chartVolume_pullback,sphereTransitionMatrix_det]

theorem ActualOriginalAngleMetricAtlas.same_actual_label_area_exists
    [T2Space Y] [CompactSpace Y] [Nonempty Y] [SecondCountableTopology Y]
    (A : ActualOriginalAngleMetricAtlas Y) :
    ∃ ν : Measure Y,IsFiniteMeasure ν ∧
      ∀ p,ν.restrict (A.chart p).source=(A.localMeasure p).restrict (A.chart p).source := by
  let U := fun p=>(A.chart p).source
  have hU (p : Y) : IsOpen (U p) := (A.chart p).open_source
  have hcover : univ ⊆ ⋃ p, U p := fun p _=>mem_iUnion.mpr ⟨p,A.centered p⟩
  obtain ⟨seq,hseq⟩ := isLindelof_univ.indexed_countable_subcover U hU hcover
  obtain ⟨ν,hν⟩ := nullArea_measure_glue_atlas U A.localMeasure
    (fun p=>(hU p).measurableSet) seq hseq A.same_label_local_measure_compatible
  have hloc : IsLocallyFiniteMeasure ν := by
    constructor
    intro p
    let e := A.chart p
    obtain ⟨K,hK,hint,hsub⟩ := exists_compact_subset e.open_source (A.centered p)
    have hKmeas := hK.isClosed.measurableSet
    have hre := congrArg (fun μ : Measure Y=>μ K) (hν p)
    have hSU : K⊆U p := hsub
    rw [Measure.restrict_apply hKmeas,Measure.restrict_apply hKmeas,inter_eq_self_of_subset_left hSU] at hre
    refine ⟨K,mem_interior_iff_mem_nhds.mp hint,?_⟩
    rw [hre]
    exact nullArea_written_chart_compact_lt_top e p volume (A.realDensity p)
      hK hsub (A.densityContinuous p)
  let _ := hloc
  exact ⟨ν,⟨isCompact_univ.measure_lt_top⟩,hν⟩

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.ActualOriginalAngleMetricAtlas.same_label_local_measure_compatible
#print axioms EMClassification.Tod4.ActualOriginalAngleMetricAtlas.same_actual_label_area_exists
