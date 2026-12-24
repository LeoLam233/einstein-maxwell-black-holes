import TOD2_WEDGE_PHYSICAL_HESSIAN
import TOD6_HORIZON_ACTUAL_FIXED_BOX_SMOOTH_SAME_GRAPH_R3

open Set Filter Function
open scoped Topology ContDiff
namespace EMClassification
noncomputable section

/-- The actual written graph remains an immersion in the common
corner chart. This checks its full original Fréchet differential,
including the literal identity in the three spatial directions. -/
theorem horizon_actual_corner_affine_graph_differential
    (A : (SpaceModel × ℝ) →L[ℝ] SpaceTimeModel) (z : SpaceTimeModel)
    (f : SpaceModel → ℝ) (x : SpaceModel) (hf : DifferentiableAt ℝ f x) :
    fderiv ℝ (fun y => z+A (y,f y)) x = A.comp ((ContinuousLinearMap.id ℝ SpaceModel).prod (fderiv ℝ f x)) := by
  exact ((A.hasFDerivAt.comp x ((hasFDerivAt_id x).prodMk hf.hasFDerivAt)).const_add z).fderiv

theorem horizon_actual_corner_affine_graph_differential_injective
    (A : (SpaceModel × ℝ) →L[ℝ] SpaceTimeModel) (z : SpaceTimeModel)
    (f : SpaceModel → ℝ) (x : SpaceModel) (hf : DifferentiableAt ℝ f x)
    (hA : Injective A) :
    Injective (fderiv ℝ (fun y => z+A (y,f y)) x) := by
  rw [horizon_actual_corner_affine_graph_differential A z f x hf]
  intro u v e
  exact congrArg Prod.fst (hA e)

end
end EMClassification
#print axioms EMClassification.horizon_actual_corner_affine_graph_differential
#print axioms EMClassification.horizon_actual_corner_affine_graph_differential_injective
