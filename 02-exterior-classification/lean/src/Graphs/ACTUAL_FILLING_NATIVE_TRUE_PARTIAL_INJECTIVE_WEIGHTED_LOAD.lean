import TOD4_GRAPH_ACTUAL_FILLING_NATIVE_SAME_LINEAR_LOAD_CURRENT_INJECTIVE_R3
import TOD4_GRAPH_ACTUAL_FILLING_NATIVE_C2_SAME_CHART_LINEAR_LOAD_CURRENT_R3
import TOD4_GRAPH_ACTUAL_FILLING_HOLDER_TRUE_GLOBAL_C2_FROM_CARRIER_R3

/-! Once each chart value is the same physical weighted
Laplacian, injectivity is the original physical Stokes argument.
It does not involve the Schauder windows or load solvers. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory TopologicalSpace Metric Matrix ContinuousLinearMap
open EMClassification.Tod3.SpinClifford
open scoped Topology Manifold ContDiff BigOperators BoundedContinuousFunction ENNReal
noncomputable section
variable {B ι : Type*} [TopologicalSpace B] [ChartedSpace SpaceModel B] [MeasurableSpace B] [BorelSpace B]
  [Nonempty B] [SecondCountableTopology B] [CompactSpace B] [T2Space B] [PreconnectedSpace B]
  [IsManifold CutModel ∞ B] [Fintype ι]

set_option maxHeartbeats 1950000 in
theorem actualFilling_native_true_partial_injective_from_same_weighted_load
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
    (α : ℝ) (α₀ : 0<α) (x₀ : B) (m : (B→ᵇℝ)→L[ℝ]ℝ)
    (L : ActualFillingNormalizedHolderDomain T α x₀→L[ℝ]ActualFillingNormalizedHolderRange T α m)
    (E : ∀ u,ActualFillingSameChartLinearLoad T
      (fun i=>actualFillingNativeWrittenPrincipal A H w (q i))
      (fun i=>actualFillingNativeWrittenDrift A H w (q i))
      (fun i=>actualHorizontalChartDensity (A.metric (q i))) u.val.1 (L u).val.1) :
    Injective L := by
  have h' (i : ι) : ContMDiffOn CutModel 𝓘(ℝ,SpaceModel) ∞ (T.chart i) (T.chart i).source := by
    rw [Tv i]
    exact hq (q i)
  have Q (u : ActualFillingNormalizedHolderDomain T α x₀) : ContMDiff CutModel 𝓘(ℝ) 2 (u.val.1:B→ℝ) :=
    actualFilling_holder_carrier_is_same_physical_C2_height T α α₀ h' x₀ u
  have R (u : ActualFillingNormalizedHolderDomain T α x₀) :
      ((L u).val.1:B→ℝ)=(actualFillingNativeC2LinearCurrent A H HC he TC w u.val.1 W (Q u)).samePhysicalDiv :=
    actualFilling_same_chart_linear_load_is_same_C2_physical_current A H HC he TC w W T
      q Tv u.val.1 (L u).val.1 (Q u) (E u)
  exact actualFilling_native_linear_operator_injective_from_same_C2_physical_current
    A H HC he TC w W w₀ ell T core α α₀ x₀ m L Q R

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualFilling_native_true_partial_injective_from_same_weighted_load
