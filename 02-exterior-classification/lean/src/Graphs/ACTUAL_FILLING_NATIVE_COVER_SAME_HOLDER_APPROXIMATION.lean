import TOD4_GRAPH_ACTUAL_FILLING_NATIVE_PREPARED_PHYSICAL_SCHAUDER_COVER
import TOD4_GRAPH_ACTUAL_FILLING_NATIVE_ACTUAL_SET_OF_APPROXIMATE_LOADS

/-! Produce smooth physical load sequences before applying the
native inverse. The exact larger Schauder windows are the
receiving charts; they are not replaced by the jet cores. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory TopologicalSpace Metric Matrix
open EMClassification.Tod3.SpinClifford
open scoped Topology Manifold ContDiff BigOperators BoundedContinuousFunction ENNReal
noncomputable section
variable {B : Type*} [TopologicalSpace B] [ChartedSpace SpaceModel B]
  [T2Space B] [MeasurableSpace B] [BorelSpace B] [Nonempty B] [SecondCountableTopology B]
  [CompactSpace B] [IsManifold CutModel ∞ B]

set_option maxHeartbeats 2450000 in
theorem actualFilling_native_prepared_cover_supplies_same_physical_Holder_load_sequences
    (A H : ActualSpatialMetricAtlas B) [IsFiniteMeasure A.volume]
    (w : B→ℝ) (α : ℝ) (α₀ : 0<α) (α₁ : α≤1)
    (J : ActualFillingPreparedPhysicalSchauderCover A H w α)
    (he : ∀ x,ContMDiffOn 𝓘(ℝ,SpaceModel) CutModel ∞ (A.chart x).symm (A.chart x).target)
    (hq : ∀ x,ContMDiffOn CutModel 𝓘(ℝ,SpaceModel) ∞ (A.chart x) (A.chart x).source) :
    ∃ C>0,∀ (f : B→ᵇℝ) (L : ℝ),0≤L→(∫ x,f x ∂A.volume)=0→
      (∀ i,ActualGraphLocalScalarHolderBound (J.core.core i) α L (f∘(J.core.chart i).symm)) →
      ∃ F : ℕ→B→ℝ,
        (∀ n,F n∈actualFillingSmoothMeanZeroCore A.volume) ∧ TendstoUniformly F f atTop ∧
        (∀ n x,|F n x|≤C*L) ∧
        ∀ n (i : J.N),ActualGraphLocalScalarHolderBound
          (closedBall (A.chart i.val i.val) (J.R i.val)) α (C*L)
          (fun y=>actualHorizontalChartDensity (A.metric i.val) y*F n ((A.chart i.val).symm y)) := by
  have tI (i : J.N) : ContMDiffOn 𝓘(ℝ,SpaceModel) CutModel ∞ (J.core.chart i).symm (J.core.chart i).target := by
    rw [J.chartRead i]
    exact he i.val
  have tC (i : J.N) : ContMDiffOn CutModel 𝓘(ℝ,SpaceModel) ∞ (J.core.chart i) (J.core.chart i).source := by
    rw [J.chartRead i]
    exact hq i.val
  have inside (i : J.N) : closedBall (A.chart i.val i.val) (J.R i.val)⊆(A.chart i.val).target :=
    (closedBall_subset_closedBall (by linarith only [J.Rpos i.val])).trans (J.Rfits i.val)
  exact actualFilling_same_physical_load_uniform_smooth_weighted_windows A J.core α α₀ α₁
    tC tI he (fun (i : J.N)=>i.val) (fun i=>J.R i.val) (fun i=>J.Rsmall i.val) inside
    (fun i=>actualHorizontalChartDensity (A.metric i.val)) (fun i=>J.densityCost i.val)
    (fun i=>J.densityCostNonneg i.val) (fun i=>J.densityBound i.val)

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualFilling_native_prepared_cover_supplies_same_physical_Holder_load_sequences
