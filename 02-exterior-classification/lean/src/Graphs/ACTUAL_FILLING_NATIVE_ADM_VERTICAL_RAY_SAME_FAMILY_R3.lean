import TOD4_GRAPH_ACTUAL_FILLING_NATIVE_ACTUAL_BANACH_PARTIAL_SAME_LOAD_R6
import TOD4_GRAPH_ACTUAL_FILLING_NATIVE_ADM_REGISTER_FAMILY_NEAR_R3

/-! The actual ADM height-ray geometry required by the
Banach height derivative is produced by the same registered
family on its original neighborhood. -/
namespace EMClassification.Tod4
open Set Filter Function TopologicalSpace MeasureTheory
open EMClassification.Tod3.SpinClifford EMClassification.Tod3.SpinWeak
open scoped Topology Manifold ContDiff BoundedContinuousFunction
noncomputable section
variable {B ι : Type*} [TopologicalSpace B] [Fintype ι]

theorem actualFilling_native_same_ADM_registration_pays_actual_vertical_height_ray
    (A : ActualSpatialMetricAtlas B) (D : ActualFillingNativeADMAtlas A)
    (T : ActualFillingHolderAtlas B ι) (α : ℝ) (x₀ : B)
    (S : (ℝ×ActualFillingNormalizedHolderDomain T α x₀)→ActualFillingC2RegisteredGraphData A)
    (s : ℝ) (u : ActualFillingNormalizedHolderDomain T α x₀)
    (N : ∀ᶠ v in 𝓝 (s,u),(S v).G=D.metricAt v.1 ∧
      (S v).read=actualFillingNativeADMRead ∧ (S v).slope=actualFillingNativeGraphSlope A v.2.val.1) :
    (S (s,u)).slope=actualFillingNativeGraphSlope A u.val.1 ∧
      ∀ (v : ActualFillingNormalizedHolderDomain T α x₀),∀ᶠ t : ℝ in 𝓝 0,
        (S (actualFillingVerticalHeightTrial s u v t)).G=(S (s,u)).G ∧
        (S (actualFillingVerticalHeightTrial s u v t)).read=(S (s,u)).read ∧
        (S (actualFillingVerticalHeightTrial s u v t)).slope=
          actualFillingNativeGraphSlope A (fun x=>u.val.1 x+t*v.val.1 x) := by
  have base := N.self_of_nhds
  refine ⟨base.2.2,?_⟩
  intro v
  filter_upwards [(actualFillingVerticalHeightTrial_limit s u v).eventually N] with t E
  refine ⟨E.1.trans base.1.symm,E.2.1.trans base.2.1.symm, E.2.2.trans ?_⟩
  rfl

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualFilling_native_same_ADM_registration_pays_actual_vertical_height_ray
