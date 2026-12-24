import TOD4_GRAPH_ACTUAL_FILLING_NATIVE_ALL_HOLDER_LOADS_SAME_PHYSICAL_INVERSE_R3
import TOD4_GRAPH_ACTUAL_FILLING_NATIVE_SURJECTIVITY_GENERIC_PHYSICAL_RANGE

/-! Extract one actual solved mean-zero load from the complete
compact Schauder result before introducing any candidate linear
operator or differentiable nonlinear branch. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory TopologicalSpace Metric Matrix ContinuousLinearMap
open EMClassification.Tod3.SpinClifford
open scoped Topology Manifold ContDiff BigOperators BoundedContinuousFunction ENNReal
noncomputable section
variable {B : Type*} [TopologicalSpace B] [ChartedSpace SpaceModel B] [MeasurableSpace B] [BorelSpace B]
  [Nonempty B] [SecondCountableTopology B] [CompactSpace B] [T2Space B] [PreconnectedSpace B]
  [IsManifold CutModel ∞ B]

omit [PreconnectedSpace B] in
set_option maxHeartbeats 1750000 in
theorem actualFilling_prepared_native_physical_solver_gives_all_chart_loads
    (A H : ActualSpatialMetricAtlas B) [IsFiniteMeasure A.volume]
    (w : B→ℝ) (α : ℝ) (α₀ : 0<α) (α₁ : α≤1) (x₀ : B)
    (J : ActualFillingPreparedPhysicalSchauderCover A H w α) (K : ActualFillingSmoothPhysicalSolver A H w)
    (he : ∀ p,ContMDiffOn 𝓘(ℝ,SpaceModel) CutModel ∞ (A.chart p).symm (A.chart p).target)
    (hq : ∀ p,ContMDiffOn CutModel 𝓘(ℝ,SpaceModel) ∞ (A.chart p) (A.chart p).source) :
    ∀ (f : B→ᵇℝ) P,0<P→(∫ x,f x ∂A.volume)=0→
      (∀ i,ActualGraphLocalScalarHolderBound (J.core.core i) α P (f∘(J.core.chart i).symm))→
      ∃ u : ActualFillingNormalizedHolderDomain J.core α x₀,
        ActualFillingSameChartLinearLoad J.core
          (fun i=>actualFillingNativeWrittenPrincipal A H w i.val)
          (fun i=>actualFillingNativeWrittenDrift A H w i.val)
          (fun i=>actualHorizontalChartDensity (A.metric i.val)) u.val.1 f := by
  obtain ⟨M,_,sol⟩ := actualFilling_every_large_Holder_load_has_same_native_solution A H w α α₀ α₁ J K x₀ he hq
  intro f P P₀ f₀ F
  have Hf : ActualNativePreparedLinearSolution A H w α J K x₀ f (M*P) := sol f P P₀ f₀ F
  obtain ⟨u,_,_,hu⟩ := Hf
  exact ⟨u,hu⟩

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualFilling_prepared_native_physical_solver_gives_all_chart_loads
