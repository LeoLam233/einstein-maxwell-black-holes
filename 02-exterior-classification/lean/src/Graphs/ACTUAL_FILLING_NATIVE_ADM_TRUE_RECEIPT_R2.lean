import TOD4_GRAPH_ACTUAL_FILLING_NATIVE_ADM_REGISTER_FAMILY_NEAR_R3

/-! Keep the actual registered family and its original metric,
read and slope certificate together. Subsequent elaboration
uses the three opaque registered fields, not the internal
construction of the moving C² chart certificate. -/
namespace EMClassification.Tod4
open Set Filter Function TopologicalSpace MeasureTheory
open EMClassification.Tod3.SpinClifford EMClassification.Tod3.SpinWeak
open scoped Topology Manifold ContDiff BigOperators BoundedContinuousFunction
noncomputable section
variable {B ι : Type*} [TopologicalSpace B] [ChartedSpace SpaceModel B]

structure ActualFillingSelectedADMReceipt
    (X R : Type*) [TopologicalSpace X] (z : X) (P : X→R→Prop) where
  field : X→R
  good : ∀ᶠ v in 𝓝 z,P v (field v)

abbrev actualFillingNativeSameRegisteredADM
    (A : ActualSpatialMetricAtlas B) (D : ActualFillingNativeADMAtlas A)
    (T : ActualFillingHolderAtlas B ι) (α : ℝ) (x₀ : B)
    (v : ℝ×ActualFillingNormalizedHolderDomain T α x₀)
    (S : ActualFillingC2RegisteredGraphData A) : Prop :=
  S.G=D.metricAt v.1 ∧ S.read=actualFillingNativeADMRead ∧ S.slope=actualFillingNativeGraphSlope A v.2.val.1

set_option maxRecDepth 3000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 1800000 in
opaque actualFillingNativeSelectTrueADMReceipt
    (A : ActualSpatialMetricAtlas B) (D : ActualFillingNativeADMAtlas A)
    (T : ActualFillingHolderAtlas B ι) (α : ℝ) (α₀ : 0<α) (x₀ : B)
    (hq : ∀ i,ContMDiffOn CutModel 𝓘(ℝ,SpaceModel) ∞ (T.chart i) (T.chart i).source)
    (he : ∀ p,ContMDiffOn 𝓘(ℝ,SpaceModel) CutModel ∞ (A.chart p).symm (A.chart p).target)
    (z : ℝ×ActualFillingNormalizedHolderDomain T α x₀)
    (Z : D.pressureAdmissible z.1 z.2.val.1)
    (E : ∀ᶠ v in 𝓝 z,D.pressureAdmissible v.1 v.2.val.1) :
    ActualFillingSelectedADMReceipt (ℝ×ActualFillingNormalizedHolderDomain T α x₀)
      (ActualFillingC2RegisteredGraphData A) z (actualFillingNativeSameRegisteredADM A D T α x₀) := by
  have H := actualFilling_native_ADM_registers_same_height_in_true_neighborhood A D T α α₀ x₀ hq he z Z E
  exact ⟨Classical.choose H,Classical.choose_spec H⟩

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualFillingNativeSelectTrueADMReceipt
