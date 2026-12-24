import TOD2_NORM_ACTUAL_STATIONARY_COORDINATE_HARMONIC_READ_R5

/-! The genuine stationary inverse and the spatial columns of
sqrt(-det g) · g⁻¹ in the original coordinates. The stationary lapse
exactly cancels before taking the divergence. -/
namespace EMClassification
open Matrix Finset
open scoped BigOperators
noncomputable section
set_option autoImplicit false

private theorem norm_actual_rest_shears_compose (θ η:Fin 3→ℝ) :
    normRestStationaryShear θ*normRestStationaryShear η=normRestStationaryShear (θ+η) := by
  ext i j
  refine Fin.cases ?_ (fun a=>?_) i
  · refine Fin.cases ?_ (fun b=>?_) j
    · simp [normRestStationaryShear,Matrix.mul_apply,Fin.sum_univ_succ]
    · simp [normRestStationaryShear,Matrix.mul_apply,Fin.sum_univ_succ,Matrix.one_apply,add_comm]
  · refine Fin.cases ?_ (fun b=>?_) j
    · simp [normRestStationaryShear,Matrix.mul_apply,Fin.sum_univ_succ]
    · simp [normRestStationaryShear,Matrix.mul_apply,Fin.sum_univ_succ,Matrix.one_apply]

private theorem norm_actual_rest_zero_shear :
    normRestStationaryShear (0:Fin 3→ℝ)=1 := by
  ext i j
  refine Fin.cases ?_ (fun a=>?_) i <;> refine Fin.cases ?_ (fun b=>?_) j <;>
    simp [normRestStationaryShear,Matrix.one_apply]
  all_goals
    intro h
    have H := congrArg Fin.val h
    simp at H

theorem norm_actual_rest_stationary_inverse_is_true
    (f:ℝ) (γ:Matrix (Fin 3) (Fin 3) ℝ) (θ:Fin 3→ℝ) (h0:f≠0) (U:IsUnit γ.det) :
    (normRestStationaryCovariant f γ θ)⁻¹=
      normRestStationaryShear (-θ)*normRestStationaryDiagonalInv f γ*(normRestStationaryShear (-θ)).transpose := by
  let L := normRestStationaryShear θ
  let M := normRestStationaryShear (-θ)
  let D := normRestStationaryDiagonal f γ
  let C := normRestStationaryDiagonalInv f γ
  let G := normRestStationaryCovariant f γ θ
  have LM : L*M=1 := by
    change normRestStationaryShear θ*normRestStationaryShear (-θ)=1
    rw [norm_actual_rest_shears_compose,add_neg_cancel,norm_actual_rest_zero_shear]
  have ML : M*L=1 := by
    change normRestStationaryShear (-θ)*normRestStationaryShear θ=1
    rw [norm_actual_rest_shears_compose,neg_add_cancel,norm_actual_rest_zero_shear]
  have Ds : D*C=1 := norm_rest_actual_stationary_diagonal_inverse f γ h0 U
  have d : G*(M*C*M.transpose)=1 := by
    change (L.transpose*D*L)*(M*C*M.transpose)=1
    calc
      _=L.transpose*(D*(L*M)*C)*M.transpose := by simp only [mul_assoc]
      _=L.transpose*M.transpose := by rw [LM,mul_one,Ds,mul_one]
      _=(M*L).transpose := (Matrix.transpose_mul M L).symm
      _=1 := by rw [ML,Matrix.transpose_one]
  have hD := congrArg Matrix.det d
  rw [Matrix.det_mul,Matrix.det_one] at hD
  have W : IsUnit G.det := ⟨⟨G.det,(M*C*M.transpose).det,hD, (mul_comm _ _).trans hD⟩,rfl⟩
  calc
    G⁻¹=G⁻¹*1 := (mul_one _).symm
    _=G⁻¹*(G*(M*C*M.transpose)) := by rw [d]
    _=(G⁻¹*G)*(M*C*M.transpose) := (mul_assoc _ _ _).symm
    _=_ := by rw [Matrix.nonsing_inv_mul G W,one_mul]

theorem norm_actual_rest_stationary_spatial_inverse_slots
    (f:ℝ) (γ:Matrix (Fin 3) (Fin 3) ℝ) (θ:Fin 3→ℝ) (h0:f≠0) (U:IsUnit γ.det) :
    let G := normRestStationaryCovariant f γ θ
    (∀ i j:Fin 3,G⁻¹ i.succ j.succ=f*(γ⁻¹) i j) ∧
    (∀ i:Fin 3,G⁻¹ i.succ 0= -f*(∑ j:Fin 3,(γ⁻¹) i j*θ j)) := by
  dsimp only
  rw [norm_actual_rest_stationary_inverse_is_true f γ θ h0 U]
  constructor
  · intro i j
    simp [normRestStationaryShear,normRestStationaryDiagonalInv,Matrix.mul_apply,Matrix.transpose_apply,
      Matrix.one_apply,Fin.sum_univ_succ]
  · intro i
    simp [normRestStationaryShear,normRestStationaryDiagonalInv,Matrix.mul_apply,Matrix.transpose_apply,
      Matrix.one_apply,Fin.sum_univ_succ,mul_assoc,mul_neg,Finset.sum_neg_distrib]
    ring

theorem norm_actual_rest_stationary_volume_exact
    (f:ℝ) (γ:Matrix (Fin 3) (Fin 3) ℝ) (θ:Fin 3→ℝ) (f0:0<f) :
    let G := normRestStationaryCovariant f γ θ
    Real.sqrt (-(G.det))=f⁻¹*Real.sqrt γ.det := by
  let G := normRestStationaryCovariant f γ θ
  have Gd : G.det= -f*((f⁻¹)^3*γ.det) := by
    unfold G normRestStationaryCovariant
    rw [Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose,norm_rest_actual_shear_det,
      norm_rest_actual_stationary_diag_det,one_mul,mul_one]
  change Real.sqrt (-G.det)=_
  rw [Gd]
  have E : -(-f*((f⁻¹)^3*γ.det))=(f⁻¹)^2*γ.det := by field_simp [f0.ne']
  rw [E,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (inv_nonneg.mpr f0.le)]

theorem norm_actual_original_harmonic_density_columns
    (f:ℝ) (γ:Matrix (Fin 3) (Fin 3) ℝ) (θ:Fin 3→ℝ) (f0:0<f) (γ0:0<γ.det) :
    let g := normRestStationaryCovariant f γ θ
    let D := Real.sqrt (-g.det)
    (∀ i j:Fin 3,D*(g⁻¹ i.succ j.succ)=Real.sqrt γ.det*(γ⁻¹ i j)) ∧
    (∀ i:Fin 3,D*(g⁻¹ i.succ 0)= -Real.sqrt γ.det*(∑ j:Fin 3,(γ⁻¹) i j*θ j)) := by
  let g := normRestStationaryCovariant f γ θ
  obtain ⟨A,B⟩ := norm_actual_rest_stationary_spatial_inverse_slots f γ θ f0.ne'
    (isUnit_iff_ne_zero.mpr γ0.ne')
  have D := norm_actual_rest_stationary_volume_exact f γ θ f0
  refine ⟨fun i j=>?_,fun i=>?_⟩
  · change Real.sqrt (-g.det)*(g⁻¹ i.succ j.succ)=_
    rw [D,A i j]
    field_simp [f0.ne']
  · change Real.sqrt (-g.det)*(g⁻¹ i.succ 0)=_
    rw [D,B i]
    field_simp [f0.ne']

end
end EMClassification
#print axioms EMClassification.norm_actual_rest_stationary_spatial_inverse_slots
#print axioms EMClassification.norm_actual_rest_stationary_volume_exact
#print axioms EMClassification.norm_actual_original_harmonic_density_columns
