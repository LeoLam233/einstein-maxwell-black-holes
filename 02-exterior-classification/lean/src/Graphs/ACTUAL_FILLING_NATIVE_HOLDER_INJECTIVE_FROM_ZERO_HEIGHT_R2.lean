import TOD4_GRAPH_ACTUAL_FILLING_NATIVE_HOLDER_DOMAIN_HEIGHT_EXT_R2

/-! A physical zero kernel is already injectivity on true
large-Hölder jets: a zero height determines every closed chart
derivative as zero. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory TopologicalSpace Metric Matrix
open scoped Topology ContDiff BigOperators BoundedContinuousFunction
noncomputable section
variable {B ι : Type*} [TopologicalSpace B]
variable {Y : Type*} [TopologicalSpace Y] [AddCommGroup Y] [Module ℝ Y]

set_option maxHeartbeats 1950000 in
theorem actualFilling_native_Holder_linear_injective_from_zero_height
    (T : ActualFillingHolderAtlas B ι) (K : ∀ i,∃ z : SpaceModel,∃ r>0,T.core i=closedBall z r)
    (α : ℝ) (α₀ : 0<α) (x₀ : B)
    (L : ActualFillingNormalizedHolderDomain T α x₀→L[ℝ]Y)
    (Z : ∀ u,L u=0→∀ x,u.val.1 x=0) : Injective L := by
  intro u v E
  let t := u-v
  have h : L t=0 :=
    (L.toLinearMap.map_sub u v).trans (sub_eq_zero.mpr E)
  have e : t=0 := actualFilling_native_Holder_domain_height_injective_on_true_closed_balls T K α α₀ x₀ t 0 (Z t h)
  have ee : u-v=0 := e
  exact sub_eq_zero.mp ee

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualFilling_native_Holder_linear_injective_from_zero_height