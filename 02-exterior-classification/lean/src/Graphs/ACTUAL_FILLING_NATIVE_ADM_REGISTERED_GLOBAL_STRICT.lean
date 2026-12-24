import TOD4_GRAPH_ACTUAL_FILLING_NATIVE_GATHER_GLOBAL_ACTUAL_ADM_PATCHES
import TOD4_GRAPH_ACTUAL_FILLING_NATIVE_ADM_HEIGHT_LOCAL_HOLDER_RESIDUAL_R3

/-! The actual compact ADM family now gives one strict local
nonlinear operator on the real closed-chart Banach carrier. It
has exactly the original mean-zero physical residual in that
neighborhood, not a surrogate or a subtracted constant. -/
namespace EMClassification.Tod4
open Set Filter Function TopologicalSpace MeasureTheory Metric ContinuousLinearMap
open EMClassification.Tod3.SpinClifford EMClassification.Tod3.SpinWeak
open scoped Topology Manifold ContDiff BigOperators BoundedContinuousFunction
noncomputable section
variable {B ι : Type*} [TopologicalSpace B] [ChartedSpace SpaceModel B] [MeasurableSpace B] [BorelSpace B]
  [Nonempty B] [SecondCountableTopology B] [T2Space B] [CompactSpace B] [IsManifold CutModel ∞ B] [Fintype ι]

set_option synthInstance.maxHeartbeats 350000 in
set_option maxHeartbeats 3100000 in
set_option backward.isDefEq.respectTransparency true in
theorem actualFilling_native_same_registered_ADM_family_has_strict_local_residual
    (A : ActualSpatialMetricAtlas B) [IsFiniteMeasure A.volume] (D : ActualFillingNativeADMAtlas A)
    (T : ActualFillingHolderAtlas B ι) (α : ℝ) (α₀ : 0<α) (x₀ : B)
    (hq : ∀ i,ContMDiffOn CutModel 𝓘(ℝ,SpaceModel) ∞ (T.chart i) (T.chart i).source)
    (he : ∀ p,ContMDiffOn 𝓘(ℝ,SpaceModel) CutModel ∞ (A.chart p).symm (A.chart p).target)
    (q : ι→B) (Tq : ∀ i,T.chart i=A.chart (q i))
    (dense : ∀ i,T.core i⊆closure (interior (T.core i)))
    (compact : ∀ i,IsCompact (T.core i : Set SpaceModel))
    (nonempty : ∀ i,(T.core i : Set SpaceModel).Nonempty)
    (C : ∀ i,ActualFillingHolderCoefficientJets (T.core i) α)
    (R : ∀ i,ActualFillingHolderADMAtomsRead (T.core i) α (D.metric (q i)) (D.shift (q i)) (C i))
    (ρ : ∀ i,actualGraphHolderSubmodule (T.core i) α)
    (ρR : ∀ i (y : T.core i),(ρ i).val.1 y=(actualHorizontalChartDensity (A.metric (q i)) y.val)⁻¹)
    (z : ℝ×ActualFillingNormalizedHolderDomain T α x₀)
    (Z : D.pressureAdmissible z.1 z.2.val.1)
    (S : (ℝ×ActualFillingNormalizedHolderDomain T α x₀)→ActualFillingC2RegisteredGraphData A)
    (N : ∀ᶠ v in 𝓝 z,(S v).G=D.metricAt v.1 ∧
      (S v).read=actualFillingNativeADMRead ∧ (S v).slope=actualFillingNativeGraphSlope A v.2.val.1) :
    let X := ActualFillingNormalizedHolderDomain T α x₀
    let Y := ActualFillingNormalizedHolderRange T α (actualFillingHolderSamePhysicalMean A.volume)
    ∃ (F : ℝ×X→Y) (L : ℝ×X→L[ℝ]Y),HasStrictFDerivAt F L z ∧
      ∀ᶠ v in 𝓝 z,((F v).val.1:B→ℝ)=(S v).residual := by
  intro X Y
  have patches : ∀ i : ι,
      ∃ Q : (ℝ×ActualFillingNormalizedHolderDomain T α x₀)→actualGraphHolderSubmodule (T.core i) α,
        (∃ d : (ℝ×ActualFillingNormalizedHolderDomain T α x₀)→L[ℝ]actualGraphHolderSubmodule (T.core i) α,
          HasStrictFDerivAt Q d z) ∧
        ∀ᶠ v in 𝓝 z,∀ x : T.core i,x.val∈interior (T.core i)→
          (Q v).val.1 x=(S v).residual ((T.chart i).symm x.val) := by
    intro i
    exact actualFilling_native_ADM_local_Holder_residual_really_is_same_global_current A D
      T α α₀ x₀ hq he i (q i) (Tq i) (dense i) (compact i) (nonempty i) (C i) (R i) (ρ i) (ρR i) z Z S N
  exact actualFilling_choose_same_finite_Holder_rows_and_glue_physical_residual
    (E:=ℝ×ActualFillingNormalizedHolderDomain T α x₀) A he T α dense S z patches

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualFilling_native_same_registered_ADM_family_has_strict_local_residual
