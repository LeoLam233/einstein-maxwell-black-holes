import integration_tod3.SpinActualSpatialVolumeAtlas
import integration_tod3.RestActualExteriorDivergenceTest

/-! Compact integration by parts on one true spatial chart with
the gluing atlas's volume measure. The compact chart boundary
is artificial, so each written derivative integrates to zero
by the full Euclidean FTC. -/
namespace EMClassification.Tod3.RestHarmonic
open Set Filter Metric MeasureTheory Function Tod4 SpinClifford Recovery
open scoped Topology BigOperators ContDiff
noncomputable section
set_option autoImplicit false

theorem rest_actual_native_spatial_compact_density_divergence_integral_zero
    {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
    [Nonempty M] [SecondCountableTopology M]
    (A : ActualSpatialMetricAtlas M) (p : M) (D : M→ℝ) (Dm : Measurable D)
    (W : Ix3→SpaceModel→ℝ) (Wc : ∀ i,ContDiff ℝ 1 (W i))
    (Wk : ∀ i,HasCompactSupport (W i)) (Wsub : ∀ i,tsupport (W i)⊆(A.chart p).target)
    (off : ∀ x∉(A.chart p).source,D x=0)
    (same : ∀ y∈(A.chart p).target,
      actualHorizontalChartDensity (A.metric p) y*D ((A.chart p).symm y)=
        ∑ i : Ix3,normCutSpatialPartial (W i) y i) :
    (∫ x,D x ∂A.volume)=0 := by
  let e := A.chart p
  let Y := fun y=>∑ i : Ix3,normCutSpatialPartial (W i) y i
  have s : MeasurableSet e.source := e.open_source.measurableSet
  have t : MeasurableSet e.target := e.open_target.measurableSet
  have eD : e.source.indicator D=D := by
    funext x
    by_cases hx : x∈e.source
    · exact indicator_of_mem hx _
    · rw [indicator_of_notMem hx,off x hx]
  have eY : e.target.indicator Y=Y := by
    funext y
    by_cases hy : y∈e.target
    · exact indicator_of_mem hy _
    · rw [indicator_of_notMem hy]
      change 0=∑ i : Ix3,normCutSpatialPartial (W i) y i
      symm
      apply Finset.sum_eq_zero
      intro i _
      unfold normCutSpatialPartial
      rw [fderiv_of_notMem_tsupport ℝ (fun h=>hy (Wsub i h))]
      rfl
  have EI (i : Ix3) : Integrable (fun y=>normCutSpatialPartial (W i) y i) :=
    (((Wc i).fderiv_right (m:=0) (by simp)).clm_apply contDiff_const).continuous.integrable_of_hasCompactSupport
      ((Wk i).fderiv_apply ℝ (endUnitAxis i))
  have E : (∫ y,Y y)=0 := by
    unfold Y
    rw [integral_finsetSum _ (fun i _=>EI i)]
    exact Finset.sum_eq_zero (fun i _=>actual_native_compact_directional_integral_zero (W i) (Wc i)
      (Wk i) (endUnitAxis i))
  calc
    _=(∫ x in e.source,D x ∂A.volume) := by rw [←integral_indicator s,eD]
    _=(∫ y in e.target,actualHorizontalChartDensity (A.metric p) y*D (e.symm y)) := by
      rw [A.volume_chart_integral p s (Subset.refl _) D Dm]
      change (∫ y in e '' e.source,actualHorizontalChartDensity (A.metric p) y*D (e.symm y))=_
      rw [e.image_source_eq_target]
    _=(∫ y in e.target,Y y) := setIntegral_congr_fun t same
    _=(∫ y,Y y) := by rw [←integral_indicator t,eY]
    _=0 := E

theorem rest_actual_native_spatial_density_testing_finite
    {M I : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
    [Nonempty M] [SecondCountableTopology M]
    (A : ActualSpatialMetricAtlas M) (K : Finset I) (p : I→M) (D : M→ℝ)
    (Dk : I→M→ℝ) (Mₖ : ∀ k∈K,Measurable (Dk k))
    (Iₖ : ∀ k∈K,Integrable (Dk k) A.volume)
    (W : I→Ix3→SpaceModel→ℝ) (Wc : ∀ k∈K,∀ i,ContDiff ℝ 1 (W k i))
    (Wk : ∀ k∈K,∀ i,HasCompactSupport (W k i))
    (Wsub : ∀ k∈K,∀ i,tsupport (W k i)⊆(A.chart (p k)).target)
    (off : ∀ k∈K,∀ x∉(A.chart (p k)).source,Dk k x=0)
    (read : ∀ k∈K,∀ y∈(A.chart (p k)).target,
      actualHorizontalChartDensity (A.metric (p k)) y*Dk k ((A.chart (p k)).symm y)=
        ∑ i : Ix3,normCutSpatialPartial (W k i) y i)
    (same : ∀ x,(∑ k∈K,Dk k x)=D x) :
    (∫ x,D x ∂A.volume)=0 := by
  rw [←funext same,integral_finsetSum K Iₖ]
  exact Finset.sum_eq_zero (fun k hk=>rest_actual_native_spatial_compact_density_divergence_integral_zero A
    (p k) (Dk k) (Mₖ k hk) (W k) (Wc k hk) (Wk k hk) (Wsub k hk) (off k hk) (read k hk))

#print axioms rest_actual_native_spatial_compact_density_divergence_integral_zero
#print axioms rest_actual_native_spatial_density_testing_finite
end
end EMClassification.Tod3.RestHarmonic
