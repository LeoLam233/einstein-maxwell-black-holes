import TOD4_GRAPH_ACTUAL_PHYSICAL_CHART_TEST_PAIRING_R4
import TOD4_GRAPH_ACTUAL_FILLING_NATIVE_COMPACT_ENERGY_TEST_R3

/-! Turn an identity of native smooth energy densities into
the integral in one actual chart. The reference density cancels
exactly once and the function outside the chosen test chart is
the true physical zero, not a second integrand. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory TopologicalSpace
open EMClassification.Tod3.SpinClifford EMClassification.Tod3.SpinWeak
open scoped Topology
noncomputable section
variable {B : Type*} [TopologicalSpace B] [MeasurableSpace B] [BorelSpace B]
  [Nonempty B] [SecondCountableTopology B]

theorem actualFilling_true_local_energy_integral_same_density
    (A : ActualSpatialMetricAtlas B) (q : B) (O : Opens SpaceModel)
    (Ot : (O : Set SpaceModel)⊆(A.chart q).target)
    (F : SpaceModel→ℝ) (T : SmoothLocalTest O F) (W : B→ℝ)
    (point : ∀ x∈(A.chart q).source,
      W x=F (A.chart q x)/actualHorizontalChartDensity (A.metric q) (A.chart q x))
    (zero : ∀ x∉(A.chart q).source,W x=0) :
    (∫ x,W x ∂A.volume)=∫ y,F y := by
  classical
  let e := A.chart q
  have E : W=actualFillingPhysicalChartTest A q F := by
    funext x
    unfold actualFillingPhysicalChartTest
    by_cases h : x∈e.source
    · rw [piecewise_eq_of_mem _ _ _ h]
      exact point x h
    · rw [piecewise_eq_of_notMem _ _ _ h]
      exact zero x h
  have P := actualFilling_physical_chart_test_pairing A q F T.1.continuous
    (T.2.2.trans Ot) (fun _=>(1:ℝ)) measurable_const
  rw [E]
  simpa only [mul_one] using P

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualFilling_true_local_energy_integral_same_density
