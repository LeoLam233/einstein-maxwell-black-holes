import TOD6_HORIZON_ACTUAL_CORNER_ORIGINAL_TRANSVERSE_PLANE_FINRANK
import TOD6_HORIZON_ACTUAL_CORNER_ORIGINAL_LIP_IFT_SAME_HEIGHT_TIME_R3

open Set Filter Function Metric
open scoped Topology ContDiff Manifold
namespace EMClassification
noncomputable section

variable {M : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]

/-- The actual edge parametrization in the original physical
chart is injective on its genuine two-dimensional transverse
domain. No point labels are merged by this local parametrization. -/
theorem horizon_corner_true_transverse_lip_physical_injOn
    (p : M) (z : SpaceTimeModel) (F : (ℝ × SpaceModel) ≃L[ℝ] SpaceTimeModel)
    (e : SpaceModel) (he : ‖e‖ = 1)
    (a u : OriginalCornerTransversePlane e → ℝ) (U : Set (OriginalCornerTransversePlane e))
    (hChart : ∀ y ∈ U, z+F (u y,(y:SpaceModel)+a y • e) ∈ (extChartAt STModel p).target) :
    InjOn (fun y => (extChartAt STModel p).symm (z+F (u y,(y:SpaceModel)+a y • e))) U := by
  intro x hx y hy hEq
  let E := extChartAt STModel p
  have h := congrArg E hEq
  change E (E.symm (z+F (u x,(x:SpaceModel)+a x • e))) =
    E (E.symm (z+F (u y,(y:SpaceModel)+a y • e))) at h
  rw [E.right_inv (hChart x hx),E.right_inv (hChart y hy)] at h
  have hZY := congrArg Prod.snd (F.injective (add_left_cancel h))
  have hAdd : originalCornerTransversePlusAxis e (x,a x) =
      originalCornerTransversePlusAxis e (y,a y) := hZY
  exact congrArg Prod.fst ((original_corner_transverse_plus_axis_bijective e he).1 hAdd)

theorem horizon_corner_true_transverse_lip_written_differential_injective
    (z : SpaceTimeModel) (F : (ℝ × SpaceModel) ≃L[ℝ] SpaceTimeModel)
    (e : SpaceModel) (he : ‖e‖ = 1)
    (a u : OriginalCornerTransversePlane e → ℝ) (y : OriginalCornerTransversePlane e)
    (ha : DifferentiableAt ℝ a y) (hu : DifferentiableAt ℝ u y) :
    Injective (fderiv ℝ (fun v => z+F (u v,(v:SpaceModel)+a v • e)) y) := by
  let T := originalCornerTransverseContinuousFrame e he
  let H := fun v : OriginalCornerTransversePlane e => z+F (u v,T (v,a v))
  have hDer := (F.toContinuousLinearMap.hasFDerivAt.comp y
    (hu.hasFDerivAt.prodMk (T.toContinuousLinearMap.hasFDerivAt.comp y
      ((hasFDerivAt_id y).prodMk ha.hasFDerivAt)))).const_add z
  have hD : HasFDerivAt H _ y := hDer
  have hEq : H = fun v => z+F (u v,(v:SpaceModel)+a v • e) := rfl
  rw [←hEq,hD.fderiv]
  intro v w hvw
  have hBoth : (fderiv ℝ u y v,T (v,fderiv ℝ a y v)) =
      (fderiv ℝ u y w,T (w,fderiv ℝ a y w)) := F.injective hvw
  exact congrArg Prod.fst (T.injective (congrArg Prod.snd hBoth))

end
end EMClassification
#print axioms EMClassification.horizon_corner_true_transverse_lip_physical_injOn
#print axioms EMClassification.horizon_corner_true_transverse_lip_written_differential_injective
