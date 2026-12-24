import TOD4_GRAPH_ACTUAL_FILLING_NATIVE_TRUE_PARTIAL_INJECTIVE_WEIGHTED_LOAD
import TOD4_GRAPH_ACTUAL_FILLING_NATIVE_SURJECTIVITY_GENERIC_PHYSICAL_RANGE

/-! The two independent parts of the actual compact inverse
are joined without unfolding the dependent Schauder cover.
The same fixed physical density appears in the pointwise
current, the range and the mean-zero solver. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory TopologicalSpace Metric Matrix ContinuousLinearMap
open EMClassification.Tod3.SpinClifford
open scoped Topology Manifold ContDiff BigOperators BoundedContinuousFunction ENNReal
noncomputable section
variable {B ι : Type*} [TopologicalSpace B] [ChartedSpace SpaceModel B] [MeasurableSpace B] [BorelSpace B]
  [Nonempty B] [SecondCountableTopology B] [CompactSpace B] [T2Space B] [PreconnectedSpace B]
  [IsManifold CutModel ∞ B] [Fintype ι]

theorem actualFilling_real_linear_height_operator_bijective_from_all_same_loads
    (A H : ActualSpatialMetricAtlas B) [IsFiniteMeasure A.volume] (HC : ∀ p,H.chart p=A.chart p)
    (he : ∀ p,ContMDiffOn 𝓘(ℝ,SpaceModel) CutModel ∞ (A.chart p).symm (A.chart p).target)
    (hq : ∀ p,ContMDiffOn CutModel 𝓘(ℝ,SpaceModel) ∞ (A.chart p) (A.chart p).source)
    (TC : ∀ p q x,x∈(A.chart p).source∩(A.chart q).source→
      ContDiffAt ℝ 2 (A.transition p q) (A.chart p x))
    (w : B→ℝ) (W : ContMDiff CutModel 𝓘(ℝ) ∞ w) (w₀ : ∀ x,0<w x)
    (ell : ∀ p y,y∈(A.chart p).target→∀ v : SpaceModel,v≠0→
      0<(∑ i : Ix3,∑ j : Ix3,((H.metric p y)⁻¹) i j*v j*v i))
    (T : ActualFillingHolderAtlas B ι) (q : ι→B) (Tv : ∀ i,T.chart i=A.chart (q i))
    (core : ∀ i,∃ z : SpaceModel,∃ r>0,T.core i=closedBall z r)
    (α : ℝ) (α₀ : 0<α) (x₀ : B)
    (L : ActualFillingNormalizedHolderDomain T α x₀→L[ℝ]
      ActualFillingNormalizedHolderRange T α (actualFillingHolderSamePhysicalMean A.volume))
    (P : ∀ u,ActualFillingSameChartLinearLoad T
      (fun i=>actualFillingNativeWrittenPrincipal A H w (q i))
      (fun i=>actualFillingNativeWrittenDrift A H w (q i))
      (fun i=>actualHorizontalChartDensity (A.metric (q i))) u.val.1 (L u).val.1)
    (solve : ∀ (f : B→ᵇℝ) b,0<b→(∫ x,f x ∂A.volume)=0→
      (∀ i,ActualGraphLocalScalarHolderBound (T.core i) α b (f∘(T.chart i).symm))→
      ∃ u : ActualFillingNormalizedHolderDomain T α x₀,
        ActualFillingSameChartLinearLoad T
          (fun i=>actualFillingNativeWrittenPrincipal A H w (q i))
          (fun i=>actualFillingNativeWrittenDrift A H w (q i))
          (fun i=>actualHorizontalChartDensity (A.metric (q i))) u.val.1 f) :
    Bijective L := by
  refine ⟨actualFilling_native_true_partial_injective_from_same_weighted_load A H HC he hq TC
    w W w₀ ell T q Tv core α α₀ x₀ (actualFillingHolderSamePhysicalMean A.volume) L P,?_⟩
  exact actualFilling_linear_surjectivity_from_true_continuous_compatible_load T α x₀ A.volume
    (fun i=>actualFillingNativeWrittenPrincipal A H w (q i))
    (fun i=>actualFillingNativeWrittenDrift A H w (q i))
    (fun i=>actualHorizontalChartDensity (A.metric (q i)))
    (fun i y Y=>by
      have h := T.core_in_target i (interior_subset Y)
      rw [Tv i] at h
      exact Real.sqrt_pos.mpr (A.metricPositive (q i) y h)) L P solve

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualFilling_real_linear_height_operator_bijective_from_all_same_loads
