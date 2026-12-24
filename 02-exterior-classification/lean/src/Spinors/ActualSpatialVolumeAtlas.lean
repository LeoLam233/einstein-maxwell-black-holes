import integration_tod3.SpinActualSpatialVolumeOverlap
import NULL_AREA_WRITTEN_OVERLAP_MEASURE_R2
import NULL_AREA_MEASURE_ATLAS
import NULL_AREA_CHART_SET_INTEGRAL_R2
import NULL_AREA_COMPACT_CHART_MASS_R3

/-! Actual spatial volume on the entire geometric test manifold.
The written local metrics, not an additional measure datum, produce
a single measure that reads the genuine determinant density in every
original chart, including charts not chosen for the countable gluing. -/
namespace EMClassification.Tod3.SpinClifford
open Set Filter Function MeasureTheory Tod4
open scoped Topology ContDiff ENNReal
noncomputable section

structure ActualSpatialMetricAtlas (M : Type*) [TopologicalSpace M] where
  chart : M→OpenPartialHomeomorph M SpaceModel
  memSource : ∀ p,p∈(chart p).source
  metric : M→SpatialCov2
  metricPositive : ∀ p x,x∈(chart p).target→0<(metric p x).det
  metricSmooth : ∀ p i j,ContDiffOn ℝ ∞ (fun y=>metric p y i j) (chart p).target
  transitionDiff : ∀ p q x,x∈(chart p).source ∩ (chart q).source→
    DifferentiableAt ℝ (fun y=>chart q ((chart p).symm y)) (chart p x)
  metricTransition : ∀ p q x,x∈(chart p).source ∩ (chart q).source→
    metric p (chart p x)=actualNativeSpatialMetricPull (metric q)
      (fun y=>chart q ((chart p).symm y)) (chart p x)

variable {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]

def ActualSpatialMetricAtlas.transition (A : ActualSpatialMetricAtlas M) (p q : M)
    (y : SpaceModel) : SpaceModel := A.chart q ((A.chart p).symm y)

omit [MeasurableSpace M] [BorelSpace M] in
theorem ActualSpatialMetricAtlas.transition_reads (A : ActualSpatialMetricAtlas M)
    {p q x : M} (hx : x∈(A.chart p).source) :
    A.transition p q (A.chart p x)=A.chart q x := by
  rw [transition,(A.chart p).left_inv hx]

def ActualSpatialMetricAtlas.chartVolume (A : ActualSpatialMetricAtlas M) (p : M) : Measure M :=
  nullAreaWrittenChartMeasure (A.chart p) p volume (actualHorizontalChartDensity (A.metric p))

omit [MeasurableSpace M] [BorelSpace M] in
theorem ActualSpatialMetricAtlas.chartDensity_continuousOn
    (A : ActualSpatialMetricAtlas M) (p : M) :
    ContinuousOn (actualHorizontalChartDensity (A.metric p)) (A.chart p).target := by
  let O := (A.chart p).target
  have H : ContDiffOn ℝ ∞ (actualHorizontalChartDensity (A.metric p)) O :=
    (actualMatrix_det_contDiffOn O (A.metric p) (A.metricSmooth p)).sqrt
      (fun y hy=>(A.metricPositive p y hy).ne')
  exact H.continuousOn

theorem ActualSpatialMetricAtlas.chartVolume_compat
    (A : ActualSpatialMetricAtlas M) (p q : M) :
    (A.chartVolume p).restrict ((A.chart p).source ∩ (A.chart q).source)=
      (A.chartVolume q).restrict ((A.chart p).source ∩ (A.chart q).source) := by
  apply nullArea_written_overlap_measure (A.chart p) (A.chart q) p q volume
    (actualHorizontalChartDensity (A.metric p)) (actualHorizontalChartDensity (A.metric q))
    (A.transition p q) (fderiv ℝ (A.transition p q))
  · intro x hx
    exact A.transition_reads hx.1
  · intro x hx
    exact (A.transitionDiff p q x hx).hasFDerivAt
  · intro x hx
    let F := A.transition p q
    let y := A.chart p x
    have E : F y=A.chart q x := A.transition_reads hx.1
    have P : 0≤(A.metric q (F y)).det := by
      rw [E]
      exact (A.metricPositive q _ ((A.chart q).map_source hx.2)).le
    have B : A.metric p y=actualNativeSpatialMetricPull (A.metric q) F y :=
      A.metricTransition p q x hx
    change Real.sqrt (A.metric p y).det=|(fderiv ℝ F y).det| *
      actualHorizontalChartDensity (A.metric q) (A.chart q x)
    rw [B,←E]
    exact actual_native_spatial_same_volume_density (A.metric q) F y P

theorem ActualSpatialMetricAtlas.volume_exists [Nonempty M] [SecondCountableTopology M]
    (A : ActualSpatialMetricAtlas M) :
    ∃ μ : Measure M,∀ p,μ.restrict (A.chart p).source=(A.chartVolume p).restrict (A.chart p).source := by
  let U := fun p : M=>(A.chart p).source
  have op (p : M) : IsOpen (U p) := (A.chart p).open_source
  have covers : univ⊆⋃ p,U p := fun x _=>mem_iUnion.mpr ⟨x,A.memSource x⟩
  obtain ⟨n,hn⟩ := isLindelof_univ.indexed_countable_subcover U op covers
  exact nullArea_measure_glue_atlas U A.chartVolume (fun p=>(op p).measurableSet) n hn A.chartVolume_compat

def ActualSpatialMetricAtlas.volume [Nonempty M] [SecondCountableTopology M]
    (A : ActualSpatialMetricAtlas M) : Measure M := Classical.choose A.volume_exists

theorem ActualSpatialMetricAtlas.volume_read [Nonempty M] [SecondCountableTopology M]
    (A : ActualSpatialMetricAtlas M) (p : M) :
    A.volume.restrict (A.chart p).source=(A.chartVolume p).restrict (A.chart p).source :=
  Classical.choose_spec A.volume_exists p

theorem ActualSpatialMetricAtlas.volume_chart_integral [Nonempty M] [SecondCountableTopology M]
    (A : ActualSpatialMetricAtlas M) (p : M) {D : Set M} (Dm : MeasurableSet D)
    (Ds : D⊆(A.chart p).source) (w : M→ℝ) (wm : Measurable w) :
    (∫ x in D,w x ∂A.volume)=
      ∫ z in (A.chart p) '' D,
        actualHorizontalChartDensity (A.metric p) z*w ((A.chart p).symm z) := by
  let e := A.chart p
  let ρ := actualHorizontalChartDensity (A.metric p)
  have R : A.volume.restrict D=(A.chartVolume p).restrict D := by
    have E := congrArg (fun ν : Measure M=>ν.restrict D) (A.volume_read p)
    rwa [Measure.restrict_restrict Dm,Measure.restrict_restrict Dm,inter_eq_self_of_subset_left Ds] at E
  have Im : MeasurableSet (e '' D) := nullArea_regular_image_borel e Dm Ds
  have T : e '' D⊆e.target := by
    rintro y ⟨x,hx,hy⟩
    rw [←hy]
    exact e.map_source (Ds hx)
  have C : ContinuousOn ρ (e '' D) := (A.chartDensity_continuousOn p).mono T
  change (∫ x,w x ∂A.volume.restrict D)=_
  rw [R]
  exact nullArea_written_chart_setIntegral e p (MeasureTheory.volume : Measure SpaceModel) ρ Dm Ds w wm (C.aemeasurable Im)
    (fun _ _=>Real.sqrt_nonneg _)

theorem ActualSpatialMetricAtlas.volume_locallyFinite
    [Nonempty M] [SecondCountableTopology M] [T2Space M] [LocallyCompactSpace M]
    (A : ActualSpatialMetricAtlas M) : IsLocallyFiniteMeasure A.volume := by
  constructor
  intro p
  let e := A.chart p
  obtain ⟨K,KK,pK,KS⟩ := exists_compact_subset e.open_source (A.memSource p)
  have KM := KK.isClosed.measurableSet
  have eK := congrArg (fun μ : Measure M=>μ K) (A.volume_read p)
  have hsub : K⊆(A.chart p).source := KS
  rw [Measure.restrict_apply KM,Measure.restrict_apply KM,inter_eq_self_of_subset_left hsub] at eK
  refine ⟨K,mem_interior_iff_mem_nhds.mp pK,?_⟩
  rw [eK]
  exact nullArea_written_chart_compact_lt_top e p (MeasureTheory.volume : Measure SpaceModel)
    (actualHorizontalChartDensity (A.metric p)) KK KS (A.chartDensity_continuousOn p)

#print axioms ActualSpatialMetricAtlas.chartVolume_compat
#print axioms ActualSpatialMetricAtlas.volume_exists
#print axioms ActualSpatialMetricAtlas.volume_chart_integral
#print axioms ActualSpatialMetricAtlas.volume_locallyFinite
end
end EMClassification.Tod3.SpinClifford

