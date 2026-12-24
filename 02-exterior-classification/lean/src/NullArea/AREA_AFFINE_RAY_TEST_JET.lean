import NULL_AREA_PROJECTED_BEAM_AXES_R2
import NULL_AREA_GRADIENT_READ

open Set Filter Function
open scoped Topology
namespace EMClassification
noncomputable section

/-- On the single affine parameter function used in the real box,
the metric contraction with the first derivative column is exactly
the derivative of the scalar test along affine ray time. -/
theorem nullArea_affine_rayTest_derivative (G : Cov2)
    (P : SpaceModel → SpaceTimeModel) (φ : SpaceTimeModel → ℝ)
    (s : ℝ) (z : LabelPlane)
    (hP : DifferentiableAt ℝ P (rayParameterFrame (s,z)))
    (hφ : DifferentiableAt ℝ φ (P (rayParameterFrame (s,z))))
    (hG : IsUnit (G (P (rayParameterFrame (s,z)))).det) :
    let c := rayParameterFrame (s,z)
    let k := fderiv ℝ P c ((EuclideanSpace.basisFun (Fin 3) ℝ) 0)
    HasDerivAt (fun t : ℝ => φ (P (rayParameterFrame (t,z))))
      (chartB G (P c) k (chartGradient G φ (P c))) s := by
  let c := rayParameterFrame (s,z)
  let k := fderiv ℝ P c ((EuclideanSpace.basisFun (Fin 3) ℝ) 0)
  have hAxis : rayParameterFrame (1,0) = (EuclideanSpace.basisFun (Fin 3) ℝ) 0 := by
    rw [← rayParameterFrame_time_axis,rayParameterFrame.apply_symm_apply]
  have hT : HasDerivAt (fun t : ℝ => (t,z)) (1,0) s :=
    (hasDerivAt_id' s).prodMk (hasDerivAt_const s z)
  have hTc : HasDerivAt (fun t : ℝ => rayParameterFrame (t,z))
      ((EuclideanSpace.basisFun (Fin 3) ℝ) 0) s := by
    rw [← hAxis]
    exact rayParameterFrame.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s hT
  have hX : HasDerivAt (fun t : ℝ => P (rayParameterFrame (t,z))) k s :=
    hP.hasFDerivAt.comp_hasDerivAt s hTc
  exact chartGradient_ray_test_jet hφ hX hG

end
end EMClassification
#print axioms EMClassification.nullArea_affine_rayTest_derivative
