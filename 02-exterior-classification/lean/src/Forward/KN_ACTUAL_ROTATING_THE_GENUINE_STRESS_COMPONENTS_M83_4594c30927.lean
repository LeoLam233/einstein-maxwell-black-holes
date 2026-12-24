import TOD4_ACTUAL_DUAL_STRESS_INVARIANCE_R2
namespace EMClassification.Tod3.Recovery
open Set Function Tod4
open scoped Topology ContDiff Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5400000

theorem kn_actual_turning_the_same_electric_and_magnetic_components_into_one_complex_phase_multiplies_every_physical_stress_slot_by_its_square_modulus
    (E B:Ix3→ℝ) (c s:ℝ):
    emStressPointMatrix ηLorentzFour (c • orthoEM2 E B+s • physicalPointDual ηLorentzFour (orthoEM2 E B) 1)=
      (c^2+s^2) • emStressPointMatrix ηLorentzFour (orthoEM2 E B):=by
  let P:=fun i=>c*E i+s*B i
  let Q:=fun i=>c*B i-s*E i
  have read:c • orthoEM2 E B+s • orthoEM2 B (fun i=> -E i)=orthoEM2 P Q:=by
    ext i j
    simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
    fin_cases i <;> fin_cases j <;> simp [orthoEM2,P,Q] <;> ring
  rw [actualHodge_flat_electric_magnetic,one_smul,read]
  ext i j
  rw [orthoPointStress_reads_sameStress,Matrix.smul_apply,smul_eq_mul,orthoPointStress_reads_sameStress]
  fin_cases i <;> fin_cases j <;>
    simp [orthoEMStress,orthoEM2,lorentzDiagonal,Fin.sum_univ_succ,P,Q] <;> ring

theorem kn_actual_one_oriented_Lorentz_frame_and_the_actual_physical_Hodge_prove_full_Maxwell_stress_invariance_under_every_real_duality_angle
    (g F J:FourMatrix) (sgn:ℝ) (hs:sgn=1∨sgn= -1)
    (hJ:IsUnit J.det) (hMet:g=J.transpose*ηLorentzFour*J) (hSkew:∀i j,F i j= -F j i)
    (c s:ℝ) (cs:c^2+s^2=1):
    emStressPointMatrix g (c • F+s • physicalPointDual g F sgn)=emStressPointMatrix g F:=by
  obtain ⟨K,hK,hG,hS⟩:=trueLorentz_frame_oriented g J sgn hs hJ hMet
  let Q:=K⁻¹
  let F₀:=Q.transpose*F*Q
  have hQK:Q*K=1:=Matrix.nonsing_inv_mul K hK
  have hQKt:K.transpose*Q.transpose=1:=by simpa only [Matrix.transpose_mul,Matrix.transpose_one] using congrArg Matrix.transpose hQK
  have form:F=K.transpose*F₀*K:=by
    calc
      _=(K.transpose*Q.transpose)*F*(Q*K):=by rw [hQKt,hQK,one_mul,mul_one]
      _=_:=by unfold F₀;noncomm_ring
  have ft:F.transpose= -F:=by ext i j;exact hSkew j i
  have t0:F₀.transpose= -F₀:=by
    unfold F₀;rw [Matrix.transpose_mul,Matrix.transpose_mul,Matrix.transpose_transpose,ft];noncomm_ring
  have sk(i j:Ix4):F₀ i j= -F₀ j i:=congrArg (fun A:FourMatrix=>A j i) t0
  have eta:ηLorentzFour.det<0:=by rw [ηLorentzFour_det];norm_num
  have neg:g.det<0:=by rw [hG];exact lorentzMetric_det_negative _ _ eta hK.ne_zero
  have dual:=physicalPointDual_covariant ηLorentzFour g F₀ F K sgn 1 hs (Or.inl rfl) eta neg hG form (by simpa only [mul_one] using hS)
  let G₀:=c • F₀+s • physicalPointDual ηLorentzFour F₀ 1
  let G:=c • F+s • physicalPointDual g F sgn
  have cov:G=K.transpose*G₀*K:=by
    change c • F+s • physicalPointDual g F sgn=K.transpose*(c • F₀+s • physicalPointDual ηLorentzFour F₀ 1)*K
    rw [Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.mul_smul,Matrix.smul_mul,Matrix.smul_mul,←form,←dual]
  have flat:emStressPointMatrix ηLorentzFour G₀=emStressPointMatrix ηLorentzFour F₀:=by
    change emStressPointMatrix ηLorentzFour (c • F₀+s • physicalPointDual ηLorentzFour F₀ 1)=emStressPointMatrix ηLorentzFour F₀
    rw [orthoEM2_general_skew F₀ sk,kn_actual_turning_the_same_electric_and_magnetic_components_into_one_complex_phase_multiplies_every_physical_stress_slot_by_its_square_modulus,cs,one_smul]
  have h:=emStressPointMatrix_covariant ηLorentzFour g G₀ G K (isUnit_iff_ne_zero.mpr eta.ne) (isUnit_iff_ne_zero.mpr neg.ne) hK hG cov
  have f:=emStressPointMatrix_covariant ηLorentzFour g F₀ F K (isUnit_iff_ne_zero.mpr eta.ne) (isUnit_iff_ne_zero.mpr neg.ne) hK hG form
  change emStressPointMatrix g G=emStressPointMatrix g F
  rw [h,f,flat]

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_one_oriented_Lorentz_frame_and_the_actual_physical_Hodge_prove_full_Maxwell_stress_invariance_under_every_real_duality_angle
