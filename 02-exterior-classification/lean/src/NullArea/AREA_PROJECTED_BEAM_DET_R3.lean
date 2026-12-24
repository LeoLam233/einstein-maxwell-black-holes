import NULL_AREA_AFFINE_PARAMETER_FRAME_R3
import NULL_AREA_WRITTEN_PROJECTED_PHYSICAL_R2

open Set Filter Function
open scoped Topology
namespace EMClassification
noncomputable section

/-- Projection off the timelike graph axis in an actual affine chart. -/
def nullAreaGraphProjection : SpaceTimeModel →L[ℝ] SpaceModel :=
  (show SpaceTimeModel →ₗ[ℝ] SpaceModel from
    { toFun := fun y => WithLp.toLp 2 (fun i : Fin 3 => y i.succ)
      map_add' := by intro x y; rfl
      map_smul' := by intro c y; rfl }).toContinuousLinearMap

theorem nullAreaGraphProjection_apply (y : SpaceTimeModel) (i : Fin 3) :
    nullAreaGraphProjection y i = y i.succ := rfl

/-- The determinant used in the Euclidean change of variables is
exactly the beam matrix determinant with the vertical row removed.
The domain has the unit-volume affine-time and sphere-label frame. -/
theorem nullAreaProjectedBeam_det (L : (ℝ × LabelPlane) →L[ℝ] SpaceTimeModel) :
    let B := EuclideanSpace.basisFun (Fin 3) ℝ
    let V := fun i => L (rayParameterFrame.symm (B i))
    (nullAreaGraphProjection.comp (L.comp rayParameterFrame.symm.toContinuousLinearMap)).det =
      ((nullFluxColumnMatrix (V 0) (V 1) (V 2)).submatrix Fin.succ Fin.succ).det := by
  let B := EuclideanSpace.basisFun (Fin 3) ℝ
  let V := fun i => L (rayParameterFrame.symm (B i))
  let J := nullAreaGraphProjection.comp (L.comp rayParameterFrame.symm.toContinuousLinearMap)
  change J.det = ((nullFluxColumnMatrix (V 0) (V 1) (V 2)).submatrix Fin.succ Fin.succ).det
  change LinearMap.det J.toLinearMap = _
  rw [← LinearMap.det_toMatrix B.toBasis J.toLinearMap]
  congr 1
  ext i j
  rw [LinearMap.toMatrix_apply]
  change nullAreaGraphProjection (V j) i = _
  rw [nullAreaGraphProjection_apply]
  fin_cases j <;> rfl

end
end EMClassification
#print axioms EMClassification.nullAreaProjectedBeam_det
