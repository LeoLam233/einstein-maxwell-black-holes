import integration_tod3.RestActualMaxwellFarHodgeSlots

/-! On the original timelike stationary chart the spatial inverse
block has an exact Schur inverse, with no nearness or new normalized
metric in the identity. This supplies smooth coefficients for
reconstructing the original Faraday field from its two potentials. -/
namespace EMClassification.Tod3.RestHarmonic
open Filter Set Tod4
open scoped Topology BigOperators ContDiff
noncomputable section
set_option autoImplicit false

def restSpatialBlock (A : Matrix Ix4 Ix4 ℝ) : Matrix Ix3 Ix3 ℝ :=
  fun i j=>A i.succ j.succ

def restStationarySchur (G : Matrix Ix4 Ix4 ℝ) : Matrix Ix3 Ix3 ℝ :=
  fun i j=>G i.succ j.succ-G i.succ 0*G 0 j.succ/G 0 0

theorem rest_spatial_inverse_block_times_schur
    (Q G : Matrix Ix4 Ix4 ℝ) (hG0 : G 0 0≠0) (hInv : Q*G=1) :
    restSpatialBlock Q*restStationarySchur G=1 := by
  ext i j
  have A : Q i.succ 0*G 0 j.succ+(∑ k : Ix3,Q i.succ k.succ*G k.succ j.succ)=
      (if i=j then 1 else 0) := by
    have h := congrArg (fun M : Matrix Ix4 Ix4 ℝ=>M i.succ j.succ) hInv
    rw [Matrix.mul_apply,Fin.sum_univ_succ,Matrix.one_apply] at h
    simpa only [Fin.succ_inj] using h
  have C : Q i.succ 0*G 0 0+(∑ k : Ix3,Q i.succ k.succ*G k.succ 0)=0 := by
    have h := congrArg (fun M : Matrix Ix4 Ix4 ℝ=>M i.succ 0) hInv
    rw [Matrix.mul_apply,Fin.sum_univ_succ,Matrix.one_apply] at h
    simpa only [Fin.succ_ne_zero,ite_false] using h
  have E : (∑ k : Ix3,Q i.succ k.succ*(G k.succ 0*G 0 j.succ/G 0 0))=
      (∑ k : Ix3,Q i.succ k.succ*G k.succ 0)*G 0 j.succ/G 0 0 := by
    simp only [div_eq_mul_inv,Finset.sum_mul]
    exact Finset.sum_congr rfl (fun k _=>by ring)
  rw [Matrix.mul_apply,Matrix.one_apply]
  change (∑ k : Ix3,Q i.succ k.succ*(G k.succ j.succ-G k.succ 0*G 0 j.succ/G 0 0))=
    (if i=j then 1 else 0)
  simp only [mul_sub,Finset.sum_sub_distrib]
  rw [E]
  have F : (∑ k : Ix3,Q i.succ k.succ*G k.succ 0)= -(Q i.succ 0*G 0 0) := by linarith only [C]
  rw [F]
  have z : -(Q i.succ 0*G 0 0)*G 0 j.succ/G 0 0= -(Q i.succ 0*G 0 j.succ) := by
    field_simp [hG0]
  rw [z]
  linarith only [A]

theorem rest_spatial_block_transpose (A : Matrix Ix4 Ix4 ℝ) :
    (restSpatialBlock A).transpose=restSpatialBlock A.transpose := rfl

theorem rest_stationary_schur_symmetric (G : Matrix Ix4 Ix4 ℝ) (hG : G.transpose=G) :
    (restStationarySchur G).transpose=restStationarySchur G := by
  ext i j
  have E (a b : Ix4) : G a b=G b a :=
    (congrArg (fun M : Matrix Ix4 Ix4 ℝ=>M a b) hG).symm
  change G j.succ i.succ-G j.succ 0*G 0 i.succ/G 0 0=
    G i.succ j.succ-G i.succ 0*G 0 j.succ/G 0 0
  rw [E j.succ i.succ,E j.succ 0,E 0 i.succ]
  ring

theorem rest_spatial_Schur_left_inverse_of_same_metric
    (G : Matrix Ix4 Ix4 ℝ) (hG : G.transpose=G) (h0 : G 0 0≠0)
    (hI : IsUnit G.det) :
    restStationarySchur G*restSpatialBlock G⁻¹=1 := by
  have q : (G⁻¹).transpose=G⁻¹ := by rw [Matrix.transpose_nonsing_inv,hG]
  have P := congrArg Matrix.transpose
    (rest_spatial_inverse_block_times_schur G⁻¹ G h0 (Matrix.nonsing_inv_mul _ hI))
  rwa [Matrix.transpose_mul,rest_stationary_schur_symmetric G hG,
    rest_spatial_block_transpose,q,Matrix.transpose_one] at P

theorem rest_pure_spatial_raised_block
    (Q S : Matrix Ix4 Ix4 ℝ) (row : ∀ j,S 0 j=0) (col : ∀ i,S i 0=0) :
    restSpatialBlock (Q*S*Q.transpose)=restSpatialBlock Q*restSpatialBlock S*(restSpatialBlock Q).transpose := by
  ext i j
  have A (p : Ix4) : (Q*S) i.succ p=∑ k : Ix3,Q i.succ k.succ*S k.succ p := by
    rw [Matrix.mul_apply,Fin.sum_univ_succ,row,mul_zero,zero_add]
  have C : (Q*S) i.succ 0=0 := by simp only [Matrix.mul_apply,col,mul_zero,Finset.sum_const_zero]
  change (Q*S*Q.transpose) i.succ j.succ=_
  rw [Matrix.mul_apply,Fin.sum_univ_succ,C,zero_mul,zero_add]
  simp only [Matrix.mul_apply,Matrix.transpose_apply,restSpatialBlock,A]

theorem rest_true_spatial_Maxwell_recovery_by_Schur
    (G F E : Matrix Ix4 Ix4 ℝ) (hG : G.transpose=G) (h0 : G 0 0≠0)
    (hI : IsUnit G.det) (hE : ∀ j,F 0 j=E 0 j) (hEt : ∀ i,F i 0=E i 0) :
    restSpatialBlock (F-E)=restStationarySchur G*
      restSpatialBlock (G⁻¹*F*(G⁻¹).transpose-G⁻¹*E*(G⁻¹).transpose)*
      (restStationarySchur G).transpose := by
  let Q := G⁻¹
  let S := F-E
  let H := restStationarySchur G
  let L := restSpatialBlock Q
  have LF : H*L=1 := rest_spatial_Schur_left_inverse_of_same_metric G hG h0 hI
  have LF' : L.transpose*H.transpose=1 := by
    simpa only [Matrix.transpose_mul,Matrix.transpose_one] using congrArg Matrix.transpose LF
  have R : Q*F*Q.transpose-Q*E*Q.transpose=Q*S*Q.transpose := by
    unfold S
    rw [mul_sub,sub_mul]
  have q : restSpatialBlock (Q*S*Q.transpose)=L*restSpatialBlock S*L.transpose :=
    rest_pure_spatial_raised_block Q S
      (fun j=>by change F 0 j-E 0 j=0; rw [hE,sub_self])
      (fun i=>by change F i 0-E i 0=0; rw [hEt,sub_self])
  change restSpatialBlock S=H*restSpatialBlock (Q*F*Q.transpose-Q*E*Q.transpose)*H.transpose
  rw [R,q]
  calc
    _=(H*L)*restSpatialBlock S*(L.transpose*H.transpose) := by rw [LF,LF',one_mul,mul_one]
    _=_ := by noncomm_ring

#print axioms rest_spatial_inverse_block_times_schur
#print axioms rest_true_spatial_Maxwell_recovery_by_Schur
end
end EMClassification.Tod3.RestHarmonic
