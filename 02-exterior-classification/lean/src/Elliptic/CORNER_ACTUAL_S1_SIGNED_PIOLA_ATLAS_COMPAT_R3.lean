import TOD4_CORNER_ACTUAL_S1_SIGNED_EXACT_PROJECTION_TEST
import integration_tod3.SpinActualSpatialPhysicalDivergence

/-! Change the source writing of an actual signed Piola
current. The projection may be critical. Only its genuinely
oriented source chart transition must be invertible. -/
namespace EMClassification.Tod4
open Set Filter Function Matrix MeasureTheory
open Tod3.SpinClifford
open scoped Topology ContDiff BigOperators
noncomputable section

theorem actualOriginalProjection_signed_adjugate_source_change
    (J R : Matrix Ix3 Ix3 ℝ) (U : Tangent)
    (r : IsUnit R.det) :
    (J*R).adjugate.mulVec U=R.det • R⁻¹.mulVec (J.adjugate.mulVec U) := by
  have M : (J*R).adjugate=R.adjugate*J.adjugate := by
    first
    | exact Matrix.adjugate_mul _ _
    | exact Matrix.adjugate_mul_distrib _ _
  have R' : R.adjugate=R.det • R⁻¹ := by
    rw [Matrix.inv_def,Ring.inverse_eq_inv,smul_smul,mul_inv_cancel₀ r.ne_zero,one_smul]
  rw [M,R',smul_mul_assoc,Matrix.smul_mulVec,Matrix.mulVec_mulVec]

theorem actualOriginalProjection_signed_density_to_same_physical_vector
    (J R : Matrix Ix3 Ix3 ℝ) (U : Tangent) (σ ρ : ℝ)
    (r : IsUnit R.det) (σ₀ : 0<σ) (relation : ρ=R.det*σ) :
    ρ⁻¹ • (J*R).adjugate.mulVec U=
      R⁻¹.mulVec (σ⁻¹ • J.adjugate.mulVec U) := by
  rw [actualOriginalProjection_signed_adjugate_source_change J R U r,relation,
    smul_smul,Matrix.mulVec_smul]
  congr 1
  field_simp [r.ne_zero,σ₀.ne']

theorem actualOriginalProjection_actual_signed_spatial_transition_jacobian_chain
    (F P : SpaceModel→SpaceModel) (x : SpaceModel)
    (dF : DifferentiableAt ℝ F (P x)) (dP : DifferentiableAt ℝ P x) :
    actualSpatialJacobian (F ∘ P) x=actualSpatialJacobian F (P x)*actualSpatialJacobian P x := by
  ext i j
  have E (a b : Ix3) (A : SpaceModel→SpaceModel) (z : SpaceModel) :
      actualSpatialJacobian A z a b=(fderiv ℝ A z (endUnitAxis b)) a :=
    actual_spatial_transfer_axis _ _ _
  rw [E,(dF.hasFDerivAt.comp x dP.hasFDerivAt).fderiv,ContinuousLinearMap.comp_apply]
  let w := fderiv ℝ P x (endUnitAxis j)
  have D : fderiv ℝ F (P x) w=
      ∑ k : Ix3,w k • fderiv ℝ F (P x) (endUnitAxis k) := by
    conv_lhs => rw [←sum_smul_endUnitAxis w,map_sum]
    simp only [map_smul]
  change (fderiv ℝ F (P x) w) i=_
  let Q : SpaceModel→L[ℝ]ℝ := PiLp.proj 2 (fun _ : Ix3=>ℝ) i
  have e := congrArg (fun a : SpaceModel=>Q a) D
  change Q (fderiv ℝ F (P x) w)=Q (∑ k : Ix3,w k • fderiv ℝ F (P x) (endUnitAxis k)) at e
  rw [map_sum] at e
  change Q (fderiv ℝ F (P x) w)=_
  rw [e,Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro k _
  rw [E,E,map_smul,smul_eq_mul]
  exact mul_comm _ _

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualOriginalProjection_signed_adjugate_source_change
#print axioms EMClassification.Tod4.actualOriginalProjection_signed_density_to_same_physical_vector
#print axioms EMClassification.Tod4.actualOriginalProjection_actual_signed_spatial_transition_jacobian_chain
