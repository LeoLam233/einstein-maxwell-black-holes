import TOD6_HORIZON_ACTUAL_CORNER_JOINT_COVARIANT_SECOND_TANGENT
import TOD6_HORIZON_ACTUAL_CORNER_PHYSICAL_CONORMAL_CONTINUOUS_AFFINE

open Function
namespace EMClassification
noncomputable section
variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- The two actual physical conormal kernels are exactly the tangent
of the lip when the original vertical spatial derivatives differ. -/
theorem original_corner_common_physical_kernel_is_lip_tangent
    (L : (ℝ × SpaceModel) ≃L[ℝ] SpaceTimeModel)
    (T : (Y × ℝ) ≃L[ℝ] SpaceModel)
    (P Q : SpaceModel →L[ℝ] ℝ) (dz dt : Y →L[ℝ] ℝ)
    (hP : ∀ u, P (T (u,dz u)) = dt u)
    (hQ : ∀ u, Q (T (u,dz u)) = dt u)
    (hGap : P (T (0,1)) ≠ Q (T (0,1)))
    (w : SpaceTimeModel)
    (hW₁ : originalCornerAmbientConormal L P w = 0)
    (hW₂ : originalCornerAmbientConormal L Q w = 0) :
    ∃ u : Y, L (dt u,T (u,dz u)) = w := by
  let A := ((ContinuousLinearEquiv.refl ℝ ℝ).prodCongr T).trans L
  let p := P.comp T.toContinuousLinearMap
  let q := Q.comp T.toContinuousLinearMap
  have hw₁ : (A.symm w).1 = p (A.symm w).2 := by
    change (L.symm w).1 = P (T (T.symm (L.symm w).2))
    rw [T.apply_symm_apply]
    exact sub_eq_zero.mp hW₁
  have hw₂ : (A.symm w).1 = q (A.symm w).2 := by
    change (L.symm w).1 = Q (T (T.symm (L.symm w).2))
    rw [T.apply_symm_apply]
    exact sub_eq_zero.mp hW₂
  exact horizon_corner_covariant_second_vector_joint_tangent A p q dz dt hP hQ hGap w hw₁ hw₂

end
end EMClassification
#print axioms EMClassification.original_corner_common_physical_kernel_is_lip_tangent
