import TOD4_HORIZONTAL_POTGRAD_SAME_FIELD_R2
import integration_tod3.RestActualMaxwellExplicitPotentialRecovery
import integration_tod3.RecoveryActualStaticSignedOriginalField

/-! For the very same real Maxwell field in an oriented Lorentz normal
frame, recover its entire component matrix from its genuine contracted
electric and magnetic normal slots. The forward equality uses B=0 and,
for the first field, E₁=B₁=0. -/
namespace EMClassification.Tod3.Recovery
open Tod4 RestHarmonic PairedGeometry SpinClifford
open scoped BigOperators Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000

theorem actual_recovery_normal_field_real_matrix_is_original_EB
    (g F J : FourMatrix) (s : ℝ) (hs : s=1 ∨ s= -1) (hg : g.det<0)
    (hJ : 0<s*J.det) (hm : ηLorentzFour=J.transpose*g*J)
    (sk : ∀ i j,F i j= -F j i) :
    let A := J.transpose*F*J
    let H := J.transpose*physicalPointDual g F s*J
    A=orthoEM2 (fun i : Ix3=>A 0 i.succ) (fun i : Ix3=>H 0 i.succ) := by
  intro A H
  have Ft : F.transpose= -F := Matrix.ext fun i j=>sk j i
  have At : A.transpose= -A := by
    unfold A
    rw [Matrix.transpose_mul,Matrix.transpose_mul,Matrix.transpose_transpose,Ft]
    noncomm_ring
  have sa (i j : Ix4) : A i j= -A j i := congrArg (fun K : FourMatrix=>K j i) At
  let e : V3 := fun i=>A 0 i.succ
  let m : V3 := ![A 2 3,A 3 1,A 1 2]
  have ae : A=orthoEM2 e m := by
    rw [orthoEM2_general_skew A sa]
    congr 1
    funext i
    fin_cases i <;> rfl
  have hd : ηLorentzFour.det<0 := by rw [ηLorentzFour_det]; norm_num
  have h := physicalPointDual_covariant g ηLorentzFour F A J 1 s
    (Or.inl rfl) hs hg hd hm rfl (by simpa only [one_mul] using hJ)
  change physicalPointDual ηLorentzFour A 1=H at h
  rw [ae,actualHodge_flat_electric_magnetic,one_smul] at h
  have mH : m=(fun i : Ix3=>H 0 i.succ) := by
    funext i
    rw [←h]
    fin_cases i <;> rfl
  exact ae.trans (congrArg (orthoEM2 e) mH)

theorem actual_recovery_first_zero_from_original_normal_fields
    (g F J : FourMatrix) (s : ℝ) (hs : s=1 ∨ s= -1) (hg : g.det<0)
    (hJ : 0<s*J.det) (hm : ηLorentzFour=J.transpose*g*J)
    (sk : ∀ i j,F i j= -F j i)
    (E : ∀ i : Ix3,(J.transpose*F*J) 0 i.succ=0)
    (B : ∀ i : Ix3,(J.transpose*physicalPointDual g F s*J) 0 i.succ=0) :
    F=0 := by
  let P := J.transpose*F*J
  have e : (fun i : Ix3=>P 0 i.succ)=0 := funext E
  have b : (fun i : Ix3=>(J.transpose*physicalPointDual g F s*J) 0 i.succ)=0 := funext B
  have p := actual_recovery_normal_field_real_matrix_is_original_EB g F J s hs hg hJ hm sk
  change P=orthoEM2 (fun i : Ix3=>P 0 i.succ) _ at p
  have z : orthoEM2 0 0=0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [orthoEM2]
  rw [e,b,z] at p
  have j : IsUnit J.det := isUnit_iff_ne_zero.mpr (right_ne_zero_of_mul hJ.ne')
  have jj := Matrix.mul_nonsing_inv _ j
  have jt : J⁻¹.transpose*J.transpose=1 := by
    simpa only [Matrix.transpose_mul,Matrix.transpose_one] using congrArg Matrix.transpose jj
  calc
    _=(J⁻¹.transpose*J.transpose)*F*(J*J⁻¹) := by rw [jt,jj,one_mul,mul_one]
    _=J⁻¹.transpose*P*J⁻¹ := by unfold P; noncomm_ring
    _=0 := by rw [p,mul_zero,zero_mul]

theorem actual_recovery_frame_pure_electric_twoform_on_all_vectors
    (e : V3) (a b : Ix4→ℝ) :
    frameTwoEval (orthoEM2 e 0) a b=
      a 0*frameTwoEval (orthoEM2 e 0) (frameUnit 0) b-
      b 0*frameTwoEval (orthoEM2 e 0) (frameUnit 0) a := by
  unfold Tod4.frameTwoEval
  simp only [Matrix.mulVec,dotProduct,Fin.sum_univ_four]
  norm_num [orthoEM2,frameUnit,Pi.single_apply]
  ring

theorem actual_recovery_same_adapted_second_is_negative_clock_wedge_normal_electric
    (g F J : FourMatrix) (s N : ℝ) (hs : s=1 ∨ s= -1) (hg : g.det<0)
    (hJ : 0<s*J.det) (hm : ηLorentzFour=J.transpose*g*J)
    (sk : ∀ i j,F i j= -F j i) (N0 : N≠0)
    (j0 : J 0 0=N⁻¹) (jS : ∀ i : Ix3,J 0 i.succ=0)
    (B : ∀ i : Ix3,(J.transpose*physicalPointDual g F s*J) 0 i.succ=0)
    (u v : Ix4→ℝ) :
    let n := J *ᵥ frameUnit 0
    let E := fun q=> -frameTwoEval F n q
    frameTwoEval F u v= -N*(u 0*E v-v 0*E u) := by
  intro n E
  let C := J.transpose*F*J
  let e : V3 := fun i=>C 0 i.succ
  have C0 : C=orthoEM2 e 0 := by
    have S := actual_recovery_normal_field_real_matrix_is_original_EB g F J s hs hg hJ hm sk
    exact S.trans (congrArg (orthoEM2 e) (show (fun i : Ix3=>(J.transpose*physicalPointDual g F s*J) 0 i.succ)=0 from funext B))
  have j : IsUnit J.det := isUnit_iff_ne_zero.mpr (right_ne_zero_of_mul hJ.ne')
  let A := J⁻¹ *ᵥ u
  let V := J⁻¹ *ᵥ v
  have lift (q : Ix4→ℝ) : J *ᵥ (J⁻¹ *ᵥ q)=q := by
    rw [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ j,Matrix.one_mulVec]
  have lt (a : Ix4→ℝ) : (J *ᵥ a) 0=N⁻¹*a 0 := by
    change (∑ k : Ix4,J 0 k*a k)=_
    rw [Fin.sum_univ_succ,j0]
    simp only [jS,zero_mul,Finset.sum_const_zero,add_zero]
  have time (q : Ix4→ℝ) : (J⁻¹ *ᵥ q) 0=N*q 0 := by
    have h := lt (J⁻¹ *ᵥ q)
    rw [lift] at h
    rw [h,←mul_assoc,mul_inv_cancel₀ N0,one_mul]
  have R := actual_recovery_frame_pure_electric_twoform_on_all_vectors e A V
  rw [←C0] at R
  change frameTwoEval (J.transpose*F*J) A V=
    A 0*frameTwoEval (J.transpose*F*J) (frameUnit 0) V-
    V 0*frameTwoEval (J.transpose*F*J) (frameUnit 0) A at R
  have At : A 0=N*u 0 := time u
  have Vt : V 0=N*v 0 := time v
  rw [frameTwoEval_pull,frameTwoEval_pull,frameTwoEval_pull,lift,lift,At,Vt] at R
  change frameTwoEval F u v= -N*(u 0*(-frameTwoEval F n v)-v 0*(-frameTwoEval F n u))
  change frameTwoEval F u v=N*u 0*frameTwoEval F n v-N*v 0*frameTwoEval F n u at R
  rw [R]
  ring

#print axioms actual_recovery_normal_field_real_matrix_is_original_EB
#print axioms actual_recovery_first_zero_from_original_normal_fields
#print axioms actual_recovery_frame_pure_electric_twoform_on_all_vectors
#print axioms actual_recovery_same_adapted_second_is_negative_clock_wedge_normal_electric
end
end EMClassification.Tod3.Recovery
