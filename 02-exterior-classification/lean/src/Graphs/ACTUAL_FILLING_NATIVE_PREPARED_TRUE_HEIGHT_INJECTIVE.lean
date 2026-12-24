import TOD4_GRAPH_ACTUAL_FILLING_NATIVE_PREPARED_SOLVER_CHART_LOAD_EXTRACT_R2
import TOD4_GRAPH_ACTUAL_FILLING_NATIVE_SAME_WEIGHTED_HEIGHT_PARTIAL_BIJECTIVE

/-! The derivative identified with the same physical divergence
has no independent solvability hypothesis. Its surjectivity is
provided by the prepared large-Hölder inverse on these same cores. -/
namespace EMClassification.Tod4
open Set Function MeasureTheory TopologicalSpace Matrix Metric
open EMClassification.Tod3.SpinClifford
open scoped Topology Manifold ContDiff BigOperators BoundedContinuousFunction
noncomputable section
variable {B : Type*} [TopologicalSpace B] [ChartedSpace SpaceModel B] [MeasurableSpace B] [BorelSpace B]
  [Nonempty B] [SecondCountableTopology B] [CompactSpace B] [T2Space B] [PreconnectedSpace B]
  [IsManifold CutModel ∞ B]

set_option maxHeartbeats 2100000 in
set_option backward.isDefEq.respectTransparency true in
theorem actualFilling_native_prepared_derivative_is_injective
    (A H : ActualSpatialMetricAtlas B) [IsFiniteMeasure A.volume] (HC : ∀ p,H.chart p=A.chart p)
    (he : ∀ p,ContMDiffOn 𝓘(ℝ,SpaceModel) CutModel ∞ (A.chart p).symm (A.chart p).target)
    (hq : ∀ p,ContMDiffOn CutModel 𝓘(ℝ,SpaceModel) ∞ (A.chart p) (A.chart p).source)
    (TC : ∀ p q x,x∈(A.chart p).source∩(A.chart q).source→
      ContDiffAt ℝ 2 (A.transition p q) (A.chart p x))
    (w : B→ℝ) (W : ContMDiff CutModel 𝓘(ℝ) ∞ w) (w₀ : ∀ x,0<w x)
    (ell : ∀ p y,y∈(A.chart p).target→∀ v : SpaceModel,v≠0→
      0<(∑ i : Ix3,∑ j : Ix3,((H.metric p y)⁻¹) i j*v j*v i))
    (α : ℝ) (α₀ : 0<α) 
    (J : ActualFillingPreparedPhysicalSchauderCover A H w α)
    (x₀ : B)
    (L : ActualFillingNormalizedHolderDomain J.core α x₀→L[ℝ]
      ActualFillingNormalizedHolderRange J.core α (actualFillingHolderSamePhysicalMean A.volume))
    (E : ∀ v,ActualFillingSameChartLinearLoad J.core
      (fun i=>actualFillingNativeWrittenPrincipal A H w i.val)
      (fun i=>actualFillingNativeWrittenDrift A H w i.val)
      (fun i=>actualHorizontalChartDensity (A.metric i.val)) v.val.1 (L v).val.1) :
    Injective L := by
  have c : ∀ i : J.N,∃ z : SpaceModel,∃ r>0,J.core.core i=closedBall z r := by
    intro i
    obtain ⟨r,p,_,H⟩ := J.coreRadius i
    exact ⟨A.chart i.val i.val,r,p,H⟩
  exact actualFilling_native_true_partial_injective_from_same_weighted_load (ι:=J.N) A H HC he hq TC
    w W w₀ ell J.core Subtype.val J.chartRead c α α₀ x₀ (actualFillingHolderSamePhysicalMean A.volume) L E

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualFilling_native_prepared_derivative_is_injective
