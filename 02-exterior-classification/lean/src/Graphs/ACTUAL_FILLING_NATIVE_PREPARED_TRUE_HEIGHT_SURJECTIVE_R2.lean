import TOD4_GRAPH_ACTUAL_FILLING_NATIVE_PREPARED_SOLVER_CHART_LOAD_EXTRACT_R2
import TOD4_GRAPH_ACTUAL_FILLING_NATIVE_SURJECTIVITY_GENERIC_PHYSICAL_RANGE

/-! The actual compact prepared inverse covers the entire
physical mean-zero range, without restricting the range to
smooth data. The chosen finite written cores and fixed metric
density are those of the derivative itself. -/
namespace EMClassification.Tod4
open Set Function MeasureTheory TopologicalSpace Matrix Metric
open EMClassification.Tod3.SpinClifford
open scoped Topology Manifold ContDiff BigOperators BoundedContinuousFunction
noncomputable section
variable {B : Type*} [TopologicalSpace B] [ChartedSpace SpaceModel B] [MeasurableSpace B] [BorelSpace B]
  [Nonempty B] [SecondCountableTopology B] [CompactSpace B] [T2Space B] 
  [IsManifold CutModel ∞ B]

set_option maxHeartbeats 2100000 in
theorem actualFilling_native_prepared_derivative_is_surjective
    (A H : ActualSpatialMetricAtlas B) [IsFiniteMeasure A.volume]
    (he : ∀ p,ContMDiffOn 𝓘(ℝ,SpaceModel) CutModel ∞ (A.chart p).symm (A.chart p).target)
    (hq : ∀ p,ContMDiffOn CutModel 𝓘(ℝ,SpaceModel) ∞ (A.chart p) (A.chart p).source)
    (w : B→ℝ) (α : ℝ) (α₀ : 0<α) (α₁ : α≤1)
    (J : ActualFillingPreparedPhysicalSchauderCover A H w α)
    (K : ActualFillingSmoothPhysicalSolver A H w) (x₀ : B)
    (L : ActualFillingNormalizedHolderDomain J.core α x₀→L[ℝ]
      ActualFillingNormalizedHolderRange J.core α (actualFillingHolderSamePhysicalMean A.volume))
    (E : ∀ v,ActualFillingSameChartLinearLoad J.core
      (fun i=>actualFillingNativeWrittenPrincipal A H w i.val)
      (fun i=>actualFillingNativeWrittenDrift A H w i.val)
      (fun i=>actualHorizontalChartDensity (A.metric i.val)) v.val.1 (L v).val.1) :
    Surjective L := by
  let p := fun i : J.N=>actualFillingNativeWrittenPrincipal A H w i.val
  let b := fun i : J.N=>actualFillingNativeWrittenDrift A H w i.val
  let d := fun i : J.N=>actualHorizontalChartDensity (A.metric i.val)
  have positive : ∀ i y,y∈interior (J.core.core i)→0<d i y := by
    intro i y Y
    have h := J.core.core_in_target i (interior_subset Y)
    rw [J.chartRead i] at h
    exact Real.sqrt_pos.mpr (A.metricPositive i.val y h)
  have onto : ∀ (f : B→ᵇℝ) P,0<P→(∫ x,f x ∂A.volume)=0→
      (∀ i,ActualGraphLocalScalarHolderBound (J.core.core i) α P (f∘(J.core.chart i).symm))→
      ∃ u : ActualFillingNormalizedHolderDomain J.core α x₀,
        ActualFillingSameChartLinearLoad J.core p b d u.val.1 f :=
    actualFilling_prepared_native_physical_solver_gives_all_chart_loads A H w α α₀ α₁ x₀ J K he hq
  exact actualFilling_linear_surjectivity_from_true_continuous_compatible_load (ι:=J.N) J.core α x₀
    A.volume p b d positive L E onto

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualFilling_native_prepared_derivative_is_surjective
