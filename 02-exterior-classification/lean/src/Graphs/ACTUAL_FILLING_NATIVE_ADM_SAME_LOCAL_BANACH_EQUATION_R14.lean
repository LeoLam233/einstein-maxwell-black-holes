import TOD4_GRAPH_ACTUAL_FILLING_NATIVE_ADM_REGISTERED_GLOBAL_STRICT
import TOD4_GRAPH_ACTUAL_FILLING_NATIVE_ADM_HEIGHT_LOCAL_HOLDER_RESIDUAL_R3
import TOD4_GRAPH_ACTUAL_FILLING_NATIVE_ADM_TRUE_RECEIPT_R2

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
theorem actualFilling_native_ADM_same_strict_local_Banach_equation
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
    (Z : D.pressureAdmissible z.1 z.2.val.1) :
    let X := ActualFillingNormalizedHolderDomain T α x₀
    let Y := ActualFillingNormalizedHolderRange T α (actualFillingHolderSamePhysicalMean A.volume)
    ∃ (F : ℝ×X→Y) (L : ℝ×X→L[ℝ]Y) (S : ℝ×X→ActualFillingC2RegisteredGraphData A),
      HasStrictFDerivAt F L z ∧
      ∀ᶠ v in 𝓝 z,((F v).val.1:B→ℝ)=(S v).residual ∧
        D.pressureAdmissible v.1 v.2.val.1 ∧ (S v).G=D.metricAt v.1 ∧
        (S v).read=actualFillingNativeADMRead ∧ (S v).slope=actualFillingNativeGraphSlope A v.2.val.1 := by
  intro X Y
  have E : ∀ᶠ v in 𝓝 z,D.pressureAdmissible v.1 v.2.val.1 :=
    actualFilling_own_ADM_pressure_is_open_on_actual_Holder_pair A D T α α₀ x₀ hq he q Tq dense compact nonempty C R z Z
  have build (S₀ : ℝ×X→ActualFillingC2RegisteredGraphData A)
      (N₀ : ∀ᶠ v in 𝓝 z,(S₀ v).G=D.metricAt v.1 ∧
        (S₀ v).read=actualFillingNativeADMRead ∧ (S₀ v).slope=actualFillingNativeGraphSlope A v.2.val.1) :
      ∃ (F : ℝ×X→Y) (L : ℝ×X→L[ℝ]Y),HasStrictFDerivAt F L z ∧
        ∀ᶠ v in 𝓝 z,((F v).val.1:B→ℝ)=(S₀ v).residual := by
    exact actualFilling_native_same_registered_ADM_family_has_strict_local_residual
      A D T α α₀ x₀ hq he q Tq dense compact nonempty C R ρ ρR z Z S₀ N₀
  let receipt : ActualFillingSelectedADMReceipt (ℝ×X) (ActualFillingC2RegisteredGraphData A) z
      (actualFillingNativeSameRegisteredADM A D T α x₀) :=
    actualFillingNativeSelectTrueADMReceipt A D T α α₀ x₀ hq he z Z E
  let S : ℝ×X→ActualFillingC2RegisteredGraphData A := receipt.field
  have N : ∀ᶠ v in 𝓝 z,(S v).G=D.metricAt v.1 ∧
      (S v).read=actualFillingNativeADMRead ∧ (S v).slope=actualFillingNativeGraphSlope A v.2.val.1 := receipt.good
  have W : ∃ (F : ℝ×X→Y) (L : ℝ×X→L[ℝ]Y),HasStrictFDerivAt F L z ∧
      ∀ᶠ v in 𝓝 z,((F v).val.1:B→ℝ)=(S v).residual := build S N
  let F : ℝ×X→Y := Classical.choose W
  have W' : ∃ (L : ℝ×X→L[ℝ]Y),HasStrictFDerivAt F L z ∧
      ∀ᶠ v in 𝓝 z,((F v).val.1:B→ℝ)=(S v).residual := Classical.choose_spec W
  let L : ℝ×X→L[ℝ]Y := Classical.choose W'
  have DL : HasStrictFDerivAt F L z ∧
      ∀ᶠ v in 𝓝 z,((F v).val.1:B→ℝ)=(S v).residual := Classical.choose_spec W'
  have Ls := DL.1
  have M := DL.2
  refine ⟨F,L,S,Ls,?_⟩
  filter_upwards [M,E,N] with v h p q
  exact ⟨h,p,q⟩

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualFilling_native_ADM_same_strict_local_Banach_equation
