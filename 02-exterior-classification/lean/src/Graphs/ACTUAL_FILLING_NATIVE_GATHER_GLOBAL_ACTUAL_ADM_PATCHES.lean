import TOD4_GRAPH_ACTUAL_FILLING_NATIVE_HOLDER_GLOBAL_MAP_SAME_CURRENT_R2

/-! The strictly differentiable local rows are selected on the
same finite closed cover before gluing the true global physical
residual. All equality germs are intersected simultaneously. -/
namespace EMClassification.Tod4
open Set Filter Function TopologicalSpace MeasureTheory Metric ContinuousLinearMap
open EMClassification.Tod3.SpinClifford EMClassification.Tod3.SpinWeak
open scoped Topology Manifold ContDiff BigOperators BoundedContinuousFunction
noncomputable section
variable {B ι E : Type*} [TopologicalSpace B] [ChartedSpace SpaceModel B] [MeasurableSpace B] [BorelSpace B]
  [Nonempty B] [SecondCountableTopology B] [T2Space B] [CompactSpace B] [IsManifold CutModel ∞ B] [Fintype ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

set_option maxHeartbeats 1700000 in
theorem actualFilling_choose_same_finite_Holder_rows_and_glue_physical_residual
    (A : ActualSpatialMetricAtlas B) [IsFiniteMeasure A.volume]
    (he : ∀ p,ContMDiffOn 𝓘(ℝ,SpaceModel) CutModel ∞ (A.chart p).symm (A.chart p).target)
    (T : ActualFillingHolderAtlas B ι) (α : ℝ)
    (dense : ∀ i,T.core i⊆closure (interior (T.core i)))
    (S : E→ActualFillingC2RegisteredGraphData A) (z : E)
    (patches : ∀ i,∃ Q : E→actualGraphHolderSubmodule (T.core i) α,
      (∃ D : E→L[ℝ]actualGraphHolderSubmodule (T.core i) α,HasStrictFDerivAt Q D z) ∧
      ∀ᶠ v in 𝓝 z,∀ x : T.core i,x.val∈interior (T.core i)→
        (Q v).val.1 x=(S v).residual ((T.chart i).symm x.val)) :
    let Y := ActualFillingNormalizedHolderRange T α (actualFillingHolderSamePhysicalMean A.volume)
    ∃ (F : E→Y) (L : E→L[ℝ]Y),HasStrictFDerivAt F L z ∧
      ∀ᶠ v in 𝓝 z,((F v).val.1:B→ℝ)=(S v).residual := by
  classical
  intro Y
  choose Q Qs Qr using patches
  choose J JS using Qs
  have H : ∀ᶠ v in 𝓝 z,∀ i (y : T.core i),y.val∈interior (T.core i)→
      (Q i v).val.1 y=(S v).residual ((T.chart i).symm y.val) :=
    Filter.eventually_all.mpr Qr
  obtain ⟨F,⟨L,DL,_⟩,E⟩ :=
    actualFilling_same_global_nonlinear_Holder_map_from_written_rows A he T α dense S z Q J JS H
  exact ⟨F,L,DL,E.mono fun _ V=>V.1⟩

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualFilling_choose_same_finite_Holder_rows_and_glue_physical_residual
