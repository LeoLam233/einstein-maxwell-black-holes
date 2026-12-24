import integration_tod3.RestActualLapseEllipticAtMaximum
import integration_tod3.RecoveryActualGreenSphericalFace

/-! The original positive three-dimensional metric coefficient
has a positive local ellipticity constant. It is produced by
a minimum of the true quadratic form on the actual Euclidean
unit sphere and elementary finite-slot perturbation. -/
namespace EMClassification.Tod3.RestHarmonic
open Set Filter Metric Function Tod4 SpinClifford Recovery Matrix
open scoped Topology ContDiff BigOperators Matrix
noncomputable section
set_option autoImplicit false

theorem rest_mass_actual_positive_matrix_has_uniform_quadratic_constant
    (A : Matrix Ix3 Ix3 ℝ) (H : ∀ v : Ix3→ℝ,v≠0→0<spinPhysicalQuadratic A v) :
    ∃ κ : ℝ,0<κ ∧ ∀ v : SpaceModel,
      κ*‖v‖^2≤spinPhysicalQuadratic A (fun i=>v i) := by
  let S := Metric.sphere (0:SpaceModel) 1
  let Q := fun v : SpaceModel=>spinPhysicalQuadratic A (fun i=>v i)
  have Qc : Continuous Q := by
    have C (i : Ix3) : Continuous (fun v : SpaceModel=>v i) :=
      (PiLp.proj 2 (fun _ : Ix3=>ℝ) i : SpaceModel→L[ℝ]ℝ).continuous
    unfold Q spinPhysicalQuadratic
    exact continuous_finsetSum _ (fun i _=>continuous_finsetSum _ (fun j _=>
      (continuous_const.mul (C i)).mul (C j)))
  have Sv (v : SpaceModel) (hv : v∈S) : ‖v‖=1 :=
    by simpa only [dist_zero_right] using Metric.mem_sphere.mp hv
  have axis : ‖endUnitAxis (0:Ix3)‖=1 := by
    have X : ‖endUnitAxis (0:Ix3)‖^2=1 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      norm_num [Fin.sum_univ_three,endUnitAxis]
    nlinarith only [X,norm_nonneg (endUnitAxis (0:Ix3))]
  have SO : S.Nonempty := ⟨endUnitAxis 0,Metric.mem_sphere.mpr (by simpa only [dist_zero_right] using axis)⟩
  obtain ⟨z,zS,zmin⟩ := (isCompact_sphere (0:SpaceModel) 1).exists_isMinOn (f:=Q) SO Qc.continuousOn
  have z0 : (fun i : Ix3=>z i)≠0 := by
    intro Z
    have Ez : z=0 := by apply PiLp.ext; exact congrFun Z
    have T := Sv z zS
    rw [Ez,norm_zero] at T
    exact zero_ne_one T
  refine ⟨Q z,H _ z0,?_⟩
  intro v
  by_cases v0 : v=0
  · subst v
    simp [Q,spinPhysicalQuadratic]
  let q := ‖v‖
  have qp : 0<q := norm_pos_iff.mpr v0
  let w := q⁻¹ • v
  have wS : w∈S := by
    apply Metric.mem_sphere.mpr
    rw [dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr qp.le)]
    change q⁻¹*q=1
    exact inv_mul_cancel₀ qp.ne'
  have M : Q z≤Q w := zmin wS
  have E : Q w=q⁻¹^2*Q v := by
    unfold Q w spinPhysicalQuadratic
    simp only [PiLp.smul_apply,smul_eq_mul,Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _=>Finset.sum_congr rfl (fun j _=>by ring))
  rw [E] at M
  have T := mul_le_mul_of_nonneg_right M (sq_nonneg q)
  have R : q⁻¹^2*Q v*q^2=Q v := by field_simp [qp.ne']
  rw [R] at T
  exact T

theorem rest_mass_actual_quadratic_perturbation_from_true_three_slots
    (A B : Matrix Ix3 Ix3 ℝ) (ε : ℝ) (ε0 : 0≤ε)
    (entry : ∀ i j,|A i j-B i j|≤ε) (v : SpaceModel) :
    spinPhysicalQuadratic A (fun i=>v i)-spinPhysicalQuadratic B (fun i=>v i)≤9*ε*‖v‖^2 := by
  have h (i : Ix3) : |v i|≤‖v‖ := PiLp.norm_apply_le v i
  have E (i j : Ix3) : (A i j-B i j)*v i*v j≤ε*‖v‖^2 := by
    have J := le_abs_self ((A i j-B i j)*v i*v j)
    apply J.trans
    rw [abs_mul,abs_mul,pow_two]
    calc
      _≤(ε*‖v‖)*‖v‖ := mul_le_mul (mul_le_mul (entry i j) (h i) (abs_nonneg _) ε0)
        (h j) (abs_nonneg _) (mul_nonneg ε0 (norm_nonneg _))
      _=_ := by ring
  unfold spinPhysicalQuadratic
  calc
    _=∑ i : Ix3,∑ j : Ix3,(A i j-B i j)*v i*v j := by simp [Fin.sum_univ_three]; ring
    _≤∑ i : Ix3,∑ j : Ix3,ε*‖v‖^2 :=
      Finset.sum_le_sum (fun i _=>Finset.sum_le_sum (fun j _=>E i j))
    _=_ := by simp; ring

#print axioms rest_mass_actual_positive_matrix_has_uniform_quadratic_constant
#print axioms rest_mass_actual_quadratic_perturbation_from_true_three_slots
end
end EMClassification.Tod3.RestHarmonic
