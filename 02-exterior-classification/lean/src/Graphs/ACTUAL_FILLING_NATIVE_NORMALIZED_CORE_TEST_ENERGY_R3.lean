import TOD4_GRAPH_ACTUAL_FILLING_NATIVE_ZERO_LIFT_DERIVATIVE_R3
import TOD4_GRAPH_ACTUAL_FILLING_NATIVE_BLOCK_LOCAL_READ_R2

/-! Pointwise reading of the same normalized native smooth
test before taking its Hilbert limit. The test normalization
does not change its gradient, and the expression is identically
zero off its physical support, in every active chart. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory TopologicalSpace Matrix
open EMClassification.Tod3.SpinWeak EMClassification.Tod3.SpinClifford
open scoped Topology Manifold ContDiff BigOperators InnerProductSpace
noncomputable section
variable {B ι : Type*} [TopologicalSpace B] [ChartedSpace SpaceModel B]
  [MeasurableSpace B] [Fintype ι]

theorem actualFilling_native_test_gradient_zero_off_physical_support
    (μ : Measure B) (e : ι→OpenPartialHomeomorph B SpaceModel)
    (he : ∀ k,ContMDiffOn 𝓘(ℝ,SpaceModel) CutModel ∞ (e k).symm (e k).target)
    (β : ι→B→ℝ) (v : B→ℝ) (V : ContMDiff CutModel 𝓘(ℝ) ∞ v)
    (x : B) (hx : x∉tsupport v) :
    actualFillingWeightedGradient e β (actualFillingSubtractPhysicalMean μ v) x=0 := by
  rw [actualFilling_mean_subtraction_keeps_actual_chart_gradient μ e he β v V]
  apply PiLp.ext
  rintro ⟨k,i⟩
  change β k x*actualFillingChartGradient (e k) v x i=0
  rw [actualFilling_native_chart_test_has_zero_jets_off_same_support (e k) v x hx i,mul_zero]

theorem actualFilling_native_normalized_test_same_physical_local_energy
    (μ : Measure B) (H : ActualSpatialMetricAtlas B)
    (he : ∀ p,ContMDiffOn 𝓘(ℝ,SpaceModel) CutModel ∞ (H.chart p).symm (H.chart p).target)
    (p : ι→B) (β : ι→B→ℝ) (βS : ∀ k,tsupport (β k)⊆(H.chart (p k)).source)
    (u : B→ℝ) (U : ContMDiff CutModel 𝓘(ℝ) ∞ u)
    (q : B) (φ : SpaceModel→ℝ)
    (V : ContMDiff CutModel 𝓘(ℝ) ∞ (actualFillingZeroLift (H.chart q) φ))
    (x : B) (hx : x∈(H.chart q).source)
    (S : ι→Set B) (a : B→ι→Matrix Ix3 Ix3 ℝ) (κ : ℝ) (w : ℝ)
    (active : ∀ k,tsupport (β k)⊆S k)
    (same : ∀ k,x∈S k→a x k=w • ((H.metric (p k) (H.chart (p k) x))⁻¹))
    (one : ∑ k,(β k x)^2=1) :
    let e := fun k=>H.chart (p k)
    let v := actualFillingZeroLift (H.chart q) φ
    let y := H.chart q x
    let h := H.metric q y
    inner ℝ (actualFillingBlockOperator (actualFillingChartBlock S a κ x)
      (actualFillingWeightedGradient e β u x))
      (actualFillingWeightedGradient e β (actualFillingSubtractPhysicalMean μ v) x)=
      w*∑ i : Ix3,∑ j : Ix3, (h⁻¹) i j*actualFillingChartGradient (H.chart q) u x j*
        chartDirectional (endUnitAxis i) φ y := by
  intro e v y h
  rw [actualFilling_mean_subtraction_keeps_actual_chart_gradient μ e (fun k=>he (p k)) β v V]
  have R := actualFilling_native_block_reads_same_true_local_smooth_energy H he p β βS u v U V
    S a κ x q hx w active same one
  change inner ℝ (actualFillingBlockOperator (actualFillingChartBlock S a κ x)
    (actualFillingWeightedGradient e β u x)) (actualFillingWeightedGradient e β v x)=
    w*actualFillingWrittenInverseEnergy h⁻¹ (actualFillingChartGradient (H.chart q) u x)
      (actualFillingChartGradient (H.chart q) v x) at R
  rw [R,actualFilling_written_inverse_energy_reads_slots]
  have D (i : Ix3) : actualFillingChartGradient (H.chart q) v x i=
    chartDirectional (endUnitAxis i) φ y :=
    actualFilling_zero_lift_native_chart_gradient_exact (H.chart q) φ x hx i
  simp only [D]

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualFilling_native_test_gradient_zero_off_physical_support
#print axioms EMClassification.Tod4.actualFilling_native_normalized_test_same_physical_local_energy
