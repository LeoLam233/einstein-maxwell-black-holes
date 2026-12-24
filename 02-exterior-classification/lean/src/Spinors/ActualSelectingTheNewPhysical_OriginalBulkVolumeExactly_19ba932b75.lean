import integration_tod3.SpinActualTheSameDoubledPhysicalAtlasCanSelectItsExtraTrueSphereChartsWithoutAnyNewMetricCompatibilityAssumption

/-! Registering the actual whole compact spherical collar charts
preserves the very same physical bulk measure. Each overlap of
the new and original choice uses the true determinant density and
the actual coordinate change; a countable disjoint Borel refinement
then proves equality on every test set. -/
namespace EMClassification.Tod3.SpinEnd
open Set Function Filter Matrix MeasureTheory Tod4 SpinClifford
open scoped Topology ContDiff ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 11800000

variable {M I : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [Nonempty M] [SecondCountableTopology M]

theorem actual_spin_any_two_compatible_native_chart_choices_of_the_same_metric_give_the_same_physical_volume
    (A B : ActualSpatialMetricAtlas M)
    (d : ∀ p q x,x∈(B.chart p).source∩(A.chart q).source→
      DifferentiableAt ℝ (A.chart q ∘ (B.chart p).symm) (B.chart p x))
    (m : ∀ p q x,x∈(B.chart p).source∩(A.chart q).source→
      B.metric p (B.chart p x)=actualNativeSpatialMetricPull (A.metric q)
        (A.chart q ∘ (B.chart p).symm) (B.chart p x)) :
    B.volume=A.volume := by
  let U := fun p=>(B.chart p).source∩(A.chart p).source
  have op (p : M) : IsOpen (U p) := (B.chart p).open_source.inter (A.chart p).open_source
  have all : univ⊆⋃ p,U p := fun x _=>mem_iUnion.mpr ⟨x,B.memSource x,A.memSource x⟩
  obtain ⟨k,kc⟩ := isLindelof_univ.indexed_countable_subcover U op all
  have Q (p : M) : (B.chartVolume p).restrict (U p)=(A.chartVolume p).restrict (U p) := by
    let e := B.chart p
    let f := A.chart p
    let F := f ∘ e.symm
    apply nullArea_written_overlap_measure e f p p volume
      (actualHorizontalChartDensity (B.metric p)) (actualHorizontalChartDensity (A.metric p)) F (fderiv ℝ F)
    · intro x hx
      exact congrArg f (e.left_inv hx.1)
    · intro x hx
      exact (d p p x hx).hasFDerivAt
    · intro x hx
      have E : F (e x)=f x := congrArg f (e.left_inv hx.1)
      have nonneg : 0≤(A.metric p (F (e x))).det := by
        rw [E]
        exact (A.metricPositive p (f x) (f.map_source hx.2)).le
      change Real.sqrt (B.metric p (e x)).det = |(fderiv ℝ F (e x)).det| * actualHorizontalChartDensity (A.metric p) (f x)
      rw [show B.metric p (e x)=actualNativeSpatialMetricPull (A.metric p) F (e x) from m p p x hx,←E]
      exact actual_native_spatial_same_volume_density (A.metric p) F (e x) nonneg
  have eq (p : M) {V : Set M} (Vm : MeasurableSet V) (VV : V⊆U p) : B.volume V=A.volume V := by
    have B₀ := congrArg (fun μ : Measure M=>μ V) (B.volume_read p)
    have A₀ := congrArg (fun μ : Measure M=>μ V) (A.volume_read p)
    have E := congrArg (fun μ : Measure M=>μ V) (Q p)
    rw [Measure.restrict_apply Vm,Measure.restrict_apply Vm,inter_eq_self_of_subset_left (VV.trans inter_subset_left)] at B₀
    rw [Measure.restrict_apply Vm,Measure.restrict_apply Vm,inter_eq_self_of_subset_left (VV.trans inter_subset_right)] at A₀
    rw [Measure.restrict_apply Vm,Measure.restrict_apply Vm,inter_eq_self_of_subset_left VV] at E
    exact B₀.trans (E.trans A₀.symm)
  ext V Vm
  obtain ⟨P,Pm,VV,D,union⟩ := rayFlux_disjoint_borel_pieces V (U ∘ k) Vm
    (fun n=>(op (k n)).measurableSet) (fun x _=>kc (mem_univ x))
  have R (n : ℕ) : B.volume (P n)=A.volume (P n) := eq (k n) (Pm n) (VV n)
  calc
    _=B.volume (⋃ n,P n) := by rw [union]
    _=∑' n,B.volume (P n) := measure_iUnion D Pm
    _=∑' n,A.volume (P n) := tsum_congr R
    _=_ := by rw [←measure_iUnion D Pm,union]

theorem ActualExtraPhysicalMetricRooms.actual_selection_of_the_genuine_new_crossing_charts_preserves_the_full_original_physical_volume
    {A : ActualSpatialMetricAtlas M} (B : ActualExtraPhysicalMetricRooms A I) (pick : M→M⊕I)
    (covers : ∀ x,x∈(B.combinedChart (pick x)).source) :
    (B.selectedSamePhysicalMetricAtlas pick covers).volume=A.volume :=
  actual_spin_any_two_compatible_native_chart_choices_of_the_same_metric_give_the_same_physical_volume
    A (B.selectedSamePhysicalMetricAtlas pick covers)
    (fun p q x h=>(B.actual_combined_room_compatibility (pick p) (.inl q) x h.1 h.2).1)
    (fun p q x h=>(B.actual_combined_room_compatibility (pick p) (.inl q) x h.1 h.2).2)

#print axioms actual_spin_any_two_compatible_native_chart_choices_of_the_same_metric_give_the_same_physical_volume
#print axioms ActualExtraPhysicalMetricRooms.actual_selection_of_the_genuine_new_crossing_charts_preserves_the_full_original_physical_volume
end
end EMClassification.Tod3.SpinEnd