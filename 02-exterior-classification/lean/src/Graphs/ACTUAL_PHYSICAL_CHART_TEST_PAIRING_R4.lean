import TOD4_GRAPH_ACTUAL_PHYSICAL_ATLAS_NULL_TRANSFER_R3
import integration_tod3.SpinActualWeakDerivative

/-! The actual Lebesgue chart test is inserted into the original
physical-volume pairing by dividing by its actual positive
determinant density. This is exact, including support and
zero extension outside the original chart. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory TopologicalSpace
open EMClassification.Tod3.SpinClifford EMClassification.Tod3.SpinWeak
open scoped Topology ContDiff BigOperators
noncomputable section

variable {B : Type*} [TopologicalSpace B] [T2Space B] [MeasurableSpace B] [BorelSpace B]
  [Nonempty B] [SecondCountableTopology B]

def actualFillingPhysicalChartTest (A : ActualSpatialMetricAtlas B) (p : B)
    (φ : SpaceModel→ℝ) : B→ℝ := by
  classical
  exact ((A.chart p).source).piecewise
    (fun x=>φ (A.chart p x)/actualHorizontalChartDensity (A.metric p) (A.chart p x))
    (fun _=>0)

omit [T2Space B] [Nonempty B] [SecondCountableTopology B] in
theorem actualFilling_physical_chart_test_measurable
    (A : ActualSpatialMetricAtlas B) (p : B) (φ : SpaceModel→ℝ) (φC : Continuous φ) :
    Measurable (actualFillingPhysicalChartTest A p φ) := by
  classical
  let e := A.chart p
  have dC : ContinuousOn (fun x=>actualHorizontalChartDensity (A.metric p) (e x)) e.source :=
    (A.chartDensity_continuousOn p).comp e.continuousOn (fun _ h=>e.map_source h)
  have d₀ (x : B) (hx : x∈e.source) :
      actualHorizontalChartDensity (A.metric p) (e x)≠0 :=
    (Real.sqrt_pos.mpr (A.metricPositive p _ (e.map_source hx))).ne'
  exact ((φC.comp_continuousOn e.continuousOn).div dC d₀).measurable_piecewise
    continuous_const.continuousOn e.open_source.measurableSet

omit [T2Space B] in
theorem actualFilling_physical_chart_test_pairing
    (A : ActualSpatialMetricAtlas B) (p : B) (φ : SpaceModel→ℝ)
    (φC : Continuous φ) (φS : tsupport φ⊆(A.chart p).target)
    (w : B→ℝ) (wM : Measurable w) :
    (∫ x,actualFillingPhysicalChartTest A p φ x*w x ∂A.volume)=
      ∫ y,φ y*w ((A.chart p).symm y) := by
  classical
  let e := A.chart p
  let R := actualHorizontalChartDensity (A.metric p)
  let Q := actualFillingPhysicalChartTest A p φ
  let a := fun x=>Q x*w x
  have aM : Measurable a := (actualFilling_physical_chart_test_measurable A p φ φC).mul wM
  have off (x : B) (hx : x∉e.source) : a x=0 := by
    change actualFillingPhysicalChartTest A p φ x*w x=0
    rw [actualFillingPhysicalChartTest,piecewise_eq_of_notMem _ _ _ hx,zero_mul]
  have E : e.source.indicator a=a := by
    funext x
    by_cases hx : x∈e.source
    · exact indicator_of_mem hx _
    · rw [indicator_of_notMem hx,off x hx]
  have Z := A.volume_chart_integral p e.open_source.measurableSet Subset.rfl a aM
  rw [←integral_indicator e.open_source.measurableSet,E] at Z
  rw [show e '' e.source=e.target from e.image_source_eq_target] at Z
  change (∫ x,a x ∂A.volume)=_
  rw [Z,←integral_indicator e.open_target.measurableSet]
  apply integral_congr_ae
  refine Eventually.of_forall (fun y=>?_ )
  by_cases hy : y∈e.target
  · have ry : 0<R y := Real.sqrt_pos.mpr (A.metricPositive p y hy)
    have source := e.map_target hy
    rw [indicator_of_mem hy]
    change R y*(actualFillingPhysicalChartTest A p φ (e.symm y)*w (e.symm y))=_
    rw [actualFillingPhysicalChartTest,piecewise_eq_of_mem _ _ _ source,e.right_inv hy]
    change R y * (φ y / R y * w (e.symm y))=φ y*w (e.symm y)
    field_simp [ry.ne']
  · rw [indicator_of_notMem hy]
    change 0=φ y*w (e.symm y)
    rw [image_eq_zero_of_notMem_tsupport (fun h=>hy (φS h)),zero_mul]

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualFilling_physical_chart_test_pairing
