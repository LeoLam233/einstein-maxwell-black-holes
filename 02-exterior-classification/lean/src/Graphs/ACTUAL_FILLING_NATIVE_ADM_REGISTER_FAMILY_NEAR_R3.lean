import TOD4_GRAPH_ACTUAL_FILLING_NATIVE_ADM_HEIGHT_PRESSURE_OPEN_R3
import TOD4_GRAPH_ACTUAL_FILLING_NATIVE_ADM_REGISTER_SAME_HEIGHT
import TOD4_GRAPH_ACTUAL_FILLING_HOLDER_TRUE_GLOBAL_C2_FROM_CARRIER_R3

/-! Totalize the same actual admissible ADM height family using
the fixed base graph outside its open neighborhood. This is done
before any nonlinear chart polynomial or Banach norm is unfolded. -/
namespace EMClassification.Tod4
open Set Filter Function TopologicalSpace MeasureTheory Metric ContinuousLinearMap
open EMClassification.Tod3.SpinClifford EMClassification.Tod3.SpinWeak
open scoped Topology Manifold ContDiff BigOperators BoundedContinuousFunction
noncomputable section
variable {B ι : Type*} [TopologicalSpace B] [ChartedSpace SpaceModel B] [Fintype ι]

set_option maxHeartbeats 1550000 in
omit [Fintype ι] in
theorem actualFilling_native_ADM_registers_same_height_in_true_neighborhood
    (A : ActualSpatialMetricAtlas B) (D : ActualFillingNativeADMAtlas A)
    (T : ActualFillingHolderAtlas B ι) (α : ℝ) (α₀ : 0<α) (x₀ : B)
    (hq : ∀ i,ContMDiffOn CutModel 𝓘(ℝ,SpaceModel) ∞ (T.chart i) (T.chart i).source)
    (he : ∀ p,ContMDiffOn 𝓘(ℝ,SpaceModel) CutModel ∞ (A.chart p).symm (A.chart p).target)
    (z : ℝ×ActualFillingNormalizedHolderDomain T α x₀)
    (Z : D.pressureAdmissible z.1 z.2.val.1)
    (E : ∀ᶠ v in 𝓝 z,D.pressureAdmissible v.1 v.2.val.1) :
    ∃ S : (ℝ×ActualFillingNormalizedHolderDomain T α x₀)→ActualFillingC2RegisteredGraphData A,
      ∀ᶠ v in 𝓝 z,(S v).G=D.metricAt v.1 ∧ (S v).read=actualFillingNativeADMRead ∧
          (S v).slope=actualFillingNativeGraphSlope A v.2.val.1 := by
  classical
  let X := ActualFillingNormalizedHolderDomain T α x₀
  have C2 (v : ℝ×X) : ContMDiff CutModel 𝓘(ℝ) 2 (v.2.val.1:B→ℝ) :=
    actualFilling_holder_carrier_is_same_physical_C2_height T α α₀ hq x₀ v.2
  let W (v : ℝ×X) := fun p=>actualFilling_written_scalar_C2_on_same_chart (A.chart p) (he p)
    (v.2.val.1:B→ℝ) (C2 v)
  let S : ℝ×X→ActualFillingC2RegisteredGraphData A :=
    fun v=>if Q : D.pressureAdmissible v.1 v.2.val.1 then D.registerSameHeight v.1 v.2.val.1 (W v) Q
      else D.registerSameHeight z.1 z.2.val.1 (W z) Z
  refine ⟨S,?_⟩
  filter_upwards [E] with v V
  simp only [S,dite_eq_left V]
  exact ⟨rfl,rfl,rfl⟩

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualFilling_native_ADM_registers_same_height_in_true_neighborhood
