import integration_tod3.RestActualInnerPhysicalCollarVolumePrice

/-! A rescaled end chart need not be one of the charts indexed by the
Gauss atlas. Its density computes exactly the original measure, not
the measure of a new atlas, when its written three-metric is the
pullback of the same physical metric on each real overlap. This is
used for the cylinder slabs without requiring the Gauss atlas to
contain a separate chart for every scale. -/
namespace EMClassification.Tod3.C30RSeatFlux
open Set Filter Function MeasureTheory Topology Tod4 SpinClifford RestHarmonic
open scoped Topology ContDiff ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5400000

variable {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [Nonempty M] [SecondCountableTopology M]

theorem the_actual_Gauss_measure_reads_the_same_induced_metric_in_an_arbitrary_genuine_smooth_end_chart
    (A : ActualSpatialMetricAtlas M) (e : OpenPartialHomeomorph M SpaceModel) (c : M)
    (h : SpatialCov2)
    (smooth : ∀ p x,x∈e.source∩(A.chart p).source →
      DifferentiableAt ℝ (A.chart p ∘ e.symm) (e x))
    (metric : ∀ p x,x∈e.source∩(A.chart p).source →
      h (e x)=actualNativeSpatialMetricPull (A.metric p) (A.chart p ∘ e.symm) (e x)) :
    A.volume.restrict e.source =
      (nullAreaWrittenChartMeasure e c volume (actualHorizontalChartDensity h)).restrict e.source := by
  let V : Measure SpaceModel := volume
  let μ : Measure M := nullAreaWrittenChartMeasure e c V (actualHorizontalChartDensity h)
  let U (p : M) := (A.chart p).source
  have agree (p : M) : μ.restrict (e.source ∩ U p) =
      (A.chartVolume p).restrict (e.source ∩ U p) := by
    apply nullArea_written_overlap_measure e (A.chart p) c p V
      (actualHorizontalChartDensity h) (actualHorizontalChartDensity (A.metric p))
      (A.chart p ∘ e.symm) (fderiv ℝ (A.chart p ∘ e.symm))
    · intro x hx
      change (A.chart p) (e.symm (e x))=_
      rw [e.left_inv hx.1]
    · intro x hx
      exact (smooth p x hx).hasFDerivAt
    · intro x hx
      let F := A.chart p ∘ e.symm
      have read : F (e x)=A.chart p x := congrArg (A.chart p : M→SpaceModel) (e.left_inv hx.1)
      have pos : 0≤(A.metric p (F (e x))).det := by
        rw [read]
        exact (A.metricPositive p _ ((A.chart p).map_source hx.2)).le
      change actualHorizontalChartDensity h (e x) =
        |(fderiv ℝ F (e x)).det| * actualHorizontalChartDensity (A.metric p) (A.chart p x)
      rw [←read]
      change Real.sqrt (h (e x)).det = _
      rw [metric p x hx]
      exact actual_native_spatial_same_volume_density (A.metric p) F (e x) pos
  have cover : univ⊆⋃ p,U p := fun x _=>mem_iUnion.mpr ⟨x,A.memSource x⟩
  obtain ⟨q,hq⟩ := isLindelof_univ.indexed_countable_subcover U (fun p=>(A.chart p).open_source) cover
  ext S Sm
  rw [Measure.restrict_apply Sm,Measure.restrict_apply Sm]
  let D := S∩e.source
  have Dm : MeasurableSet D := Sm.inter e.open_source.measurableSet
  have coverD : D⊆⋃n,U (q n) := (subset_univ D).trans hq
  obtain ⟨P,Pm,Pu,Papart,PD⟩ :=
    rayFlux_disjoint_borel_pieces D (U ∘ q) Dm
      (fun n=>(A.chart (q n)).open_source.measurableSet) coverD
  have row (n : ℕ) : A.volume (P n)=μ (P n) := by
    have sub : P n⊆U (q n) := Pu n
    have pD : P n⊆D := by
      rw [←PD]
      exact subset_iUnion P n
    have overlap : P n⊆e.source ∩ U (q n) :=
      fun x hx=>⟨(pD hx).2,sub hx⟩
    have u := congrArg (fun ν : Measure M=>ν (P n)) (A.volume_read (q n))
    rw [Measure.restrict_apply (Pm n),Measure.restrict_apply (Pm n),
      inter_eq_self_of_subset_left sub] at u
    have v := congrArg (fun ν : Measure M=>ν (P n)) (agree (q n))
    rw [Measure.restrict_apply (Pm n),Measure.restrict_apply (Pm n),
      inter_eq_self_of_subset_left overlap] at v
    exact u.trans v.symm
  change A.volume D=μ D
  rw [←PD,measure_iUnion Papart Pm,measure_iUnion Papart Pm]
  exact tsum_congr row

theorem the_same_physical_volume_of_a_genuine_end_window_is_bounded_by_its_own_scaled_coordinate_density
    (A : ActualSpatialMetricAtlas M) (e : OpenPartialHomeomorph M SpaceModel)
    (c : M) (h : SpatialCov2)
    (smooth : ∀ p x,x∈e.source∩(A.chart p).source →
      DifferentiableAt ℝ (A.chart p ∘ e.symm) (e x))
    (metric : ∀ p x,x∈e.source∩(A.chart p).source →
      h (e x)=actualNativeSpatialMetricPull (A.metric p) (A.chart p ∘ e.symm) (e x))
    (S : Set M) (Sm : MeasurableSet S) (Ss : S⊆e.source)
    (I : Set SpaceModel) (sub : e '' S⊆I)
    (D : ℝ) (cap : ∀y∈e '' S,actualHorizontalChartDensity h y≤D) :
    A.volume S≤ENNReal.ofReal D*(volume : Measure SpaceModel) I := by
  let ρ := actualHorizontalChartDensity h
  let V : Measure SpaceModel := volume
  let μ : Measure M := nullAreaWrittenChartMeasure e c V ρ
  have Im := nullArea_regular_image_borel e Sm Ss
  have R : A.volume S=μ S := by
    have E := congrArg (fun ν : Measure M=>ν S)
      (the_actual_Gauss_measure_reads_the_same_induced_metric_in_an_arbitrary_genuine_smooth_end_chart
        A e c h smooth metric)
    rwa [Measure.restrict_apply Sm,Measure.restrict_apply Sm,inter_eq_self_of_subset_left Ss] at E
  have J : μ S=(V.withDensity (fun y=>ENNReal.ofReal (ρ y))) (e '' S) := by
    change nullAreaWrittenChartMeasure e c V ρ S=_
    rw [nullAreaWrittenChartMeasure_apply e c V ρ Sm,inter_eq_self_of_subset_left Ss]
  have Z : ∀ᵐ y ∂V.restrict (e '' S),ENNReal.ofReal (ρ y)≤ENNReal.ofReal D :=
    (ae_restrict_mem Im).mono (fun y hy=>ENNReal.ofReal_le_ofReal (cap y hy))
  have T := lintegral_mono_ae Z
  rw [lintegral_const,Measure.restrict_apply_univ] at T
  rw [R,J,withDensity_apply _ Im]
  apply T.trans
  gcongr

#print axioms the_actual_Gauss_measure_reads_the_same_induced_metric_in_an_arbitrary_genuine_smooth_end_chart
#print axioms the_same_physical_volume_of_a_genuine_end_window_is_bounded_by_its_own_scaled_coordinate_density
end
end EMClassification.Tod3.C30RSeatFlux
