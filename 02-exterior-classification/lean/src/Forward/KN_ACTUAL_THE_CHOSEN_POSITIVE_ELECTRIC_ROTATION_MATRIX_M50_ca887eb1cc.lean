import integration_tod3.RecoveryActualRotatingLengthSamePhysicalFields
import integration_tod3.SpinActualPhysicalOrientationFrame

/-! No axial or orthonormal starting coordinates.
The true h-volume density times det of the positive dual triad is one.
This identifies the real native flux rows with the 2-form in the
same spin frame used in the equality/Bochner argument. -/
namespace EMClassification.Tod3.Recovery
open Set Filter Function SpinClifford PairedGeometry Tod4
open scoped Topology Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4300000

def knActualPhysicalSpinFluxMatrix (v:Tangent):SpinRealMatrix:=fun i j=>horizontalCurvatureMatrix v i j

theorem kn_actual_any_three_dimensional_jacobian_pulls_back_the_area_matrix_of_its_image_vector_with_its_signed_determinant
    (J:SpinRealMatrix) (v:Tangent):
    J.transpose*(knActualPhysicalSpinFluxMatrix (J *ᵥ v))*J=J.det • (knActualPhysicalSpinFluxMatrix v):=by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply,Matrix.transpose_apply,Matrix.mulVec,dotProduct,Fin.sum_univ_three,
      knActualPhysicalSpinFluxMatrix,horizontalCurvatureMatrix,Matrix.det_fin_three] <;> ring

theorem kn_actual_the_positive_true_spatial_spin_frame_declares_the_source_Hodge_flux_in_its_own_oriented_electric_components
    (h:SpinRealMatrix) (e:Tangent) (hs:∀i j,h i j=h j i)
    (hp:∀v:Tangent,v≠0→0<spinPhysicalQuadratic h v):
    let J:=actualSpinFrame h
    Real.sqrt h.det*J.det=1 ∧
      J.transpose*((Real.sqrt h.det) • (knActualPhysicalSpinFluxMatrix (h⁻¹ *ᵥ e)))*J=
        (knActualPhysicalSpinFluxMatrix (J.transpose *ᵥ e)):=by
  intro J
  let C:=actualSpinCoframe h
  obtain ⟨gram,sign⟩:=actual_spin_coframe_gram_positive h hs hp
  have vol:h.det=C.det^2:=by rw [←gram,Matrix.det_mul,Matrix.det_transpose,pow_two]
  have cj:C.det*J.det=1:=by
    have z:=congrArg Matrix.det (actual_spin_coframe_dual_exact h hs hp).1
    simpa only [Matrix.det_mul,Matrix.det_one] using z
  have vd:Real.sqrt h.det*J.det=1:=by rw [vol,Real.sqrt_sq sign.le];exact cj
  refine ⟨vd,?_⟩
  have vec:h⁻¹ *ᵥ e=J *ᵥ (J.transpose *ᵥ e):=by rw [actual_native_spin_h_inverse_same_frame h hs hp,Matrix.mulVec_mulVec]
  rw [vec,Matrix.mul_smul,Matrix.smul_mul,kn_actual_any_three_dimensional_jacobian_pulls_back_the_area_matrix_of_its_image_vector_with_its_signed_determinant,smul_smul,vd,one_smul]

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_the_positive_true_spatial_spin_frame_declares_the_source_Hodge_flux_in_its_own_oriented_electric_components
