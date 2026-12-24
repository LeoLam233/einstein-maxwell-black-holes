import TOD6_OTHER_END_ACTUAL_TWO_DIMENSIONAL_PROJECTED_JACOBIAN_R2
open Set
open scoped BigOperators
namespace EMClassification
noncomputable section
variable {X : Type*} [AddCommGroup X] [Module ℝ X]

/-- Bilinear form on the SAME Cartesian vectors induced by a physical
projection into the two genuine Euclidean target axes. -/
def otherEndPlanePair (P : X →ₗ[ℝ] LabelPlane) : X →ₗ[ℝ] X →ₗ[ℝ] ℝ where
  toFun u :=
    { toFun := fun v => (P u) 0 * (P v) 0 + (P u) 1 * (P v) 1
      map_add' := by
        intro v w
        simp only [map_add,PiLp.add_apply]
        ring
      map_smul' := by
        intro c v
        simp only [map_smul,PiLp.smul_apply,smul_eq_mul,RingHom.id_apply]
        ring }
  map_add' := by
    intro u v
    apply LinearMap.ext
    intro w
    change ((P (u+v)) 0 * (P w) 0 + (P (u+v)) 1 * (P w) 1) =
      ((P u) 0 * (P w) 0 + (P u) 1 * (P w) 1) +
      ((P v) 0 * (P w) 0 + (P v) 1 * (P w) 1)
    simp only [map_add,PiLp.add_apply]
    ring
  map_smul' := by
    intro c u
    apply LinearMap.ext
    intro w
    change ((P (c • u)) 0 * (P w) 0 + (P (c • u)) 1 * (P w) 1) =
      c * ((P u) 0 * (P w) 0 + (P u) 1 * (P w) 1)
    simp only [map_smul,PiLp.smul_apply,smul_eq_mul]
    ring

theorem other_end_plane_pair_symm (P : X →ₗ[ℝ] LabelPlane) (u v : X) :
    otherEndPlanePair P u v = otherEndPlanePair P v u := by
  change (P u) 0 * (P v) 0 + (P u) 1 * (P v) 1 =
    (P v) 0 * (P u) 0 + (P v) 1 * (P u) 1
  ring

theorem other_end_plane_pair_diag (P : X →ₗ[ℝ] LabelPlane) (v : X) :
    otherEndPlanePair P v v = ‖P v‖^2 := by
  rw [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_two]
  change (P v) 0 * (P v) 0 + (P v) 1 * (P v) 1 = _
  simp [pow_two]

end
end EMClassification
#print axioms EMClassification.other_end_plane_pair_symm
#print axioms EMClassification.other_end_plane_pair_diag

