import TOD2_NORM_ADAPTED_LORENTZ_MODEL_R3
import TOD4_LORENTZ_HODGE_SQUARE_R6
open scoped Matrix BigOperators
namespace EMClassification.Tod4
noncomputable section

/-- Translate the normalized first vector of the model Lorentz
adapted frame into the inverse first column of its written matrix. -/
theorem other_end_actual_normal_adapted_written_matrix
    (n : Ix4 → ℝ)
    (h : normLorentzPair (n 0,fun i : Ix3 => n i.succ) (n 0,fun i : Ix3 => n i.succ) = -1) :
    ∃ J : FourMatrix, IsUnit J.det ∧ ηLorentzFour = J.transpose*ηLorentzFour*J ∧
      ∀ i, J⁻¹ i 0 = n i := by
  let a : NormLorentzPair := (n 0,fun i : Ix3 => n i.succ)
  obtain ⟨e,hOrth,hRows⟩ := norm_model_adapted_frame a h
  let f : Ix4 → NormLorentzPair := Fin.cases a e
  let C : FourMatrix := fun i j => Fin.cases (f j).1 (f j).2 i
  have hc : ∀ i, C i 0 = n i := by
    intro i
    refine Fin.cases ?_ (fun k => ?_) i <;> rfl
  have hηEval (i j : Ix4) : ηLorentzFour i j = if i = j then (if i = 0 then -1 else 1) else 0 := by
    fin_cases i <;> fin_cases j <;> norm_num [ηLorentzFour,Tod3.Recovery.mpChartDiagonal]
  have hCoef (i j : Ix4) : (C.transpose * ηLorentzFour * C) i j = normLorentzPair (f i) (f j) := by
    have hDiag : ηLorentzFour = Matrix.diagonal (fun k : Ix4 => if k = 0 then (-1:ℝ) else 1) := by
      ext a b
      rw [hηEval,Matrix.diagonal_apply]
    rw [hDiag,Matrix.mul_apply]
    simp only [Matrix.mul_diagonal,Matrix.transpose_apply]
    rw [Fin.sum_univ_succ]
    simp [C,normLorentzPair,neg_mul,mul_comm]
  have hGram : C.transpose * ηLorentzFour * C = ηLorentzFour := by
    ext i j
    rw [hCoef,hηEval]
    refine Fin.cases ?_ (fun i' => ?_) i
    · refine Fin.cases ?_ (fun j' => ?_) j
      · change normLorentzPair a a = -1
        exact h
      · rw [ite_eq_right (Fin.succ_ne_zero j').symm]
        exact hOrth j'
    · refine Fin.cases ?_ (fun j' => ?_) j
      · have hm := hOrth i'
        change normLorentzPair (e i') a = _
        simpa [normLorentzPair, mul_comm] using hm
      · simpa [f] using hRows i' j'
  have hC : IsUnit C.det := by
    apply isUnit_iff_ne_zero.mpr
    intro hz
    have hd := congrArg Matrix.det hGram
    rw [Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose,hz,zero_mul,zero_mul,ηLorentzFour_det] at hd
    norm_num at hd
  let J := C⁻¹
  have hJC : J*C = 1 := Matrix.nonsing_inv_mul C hC
  have hCJ : C*J = 1 := Matrix.mul_nonsing_inv C hC
  have hJ : IsUnit J.det := by
    apply isUnit_iff_ne_zero.mpr
    intro hz
    have hd := congrArg Matrix.det hJC
    rw [Matrix.det_mul,hz,zero_mul,Matrix.det_one] at hd
    norm_num at hd
  have hJinv : J⁻¹ = C := by
    calc
      J⁻¹ = J⁻¹*(J*C) := by rw [hJC,mul_one]
      _ = C := by rw [←mul_assoc,Matrix.nonsing_inv_mul J hJ,one_mul]
  refine ⟨J,hJ,?_ ,fun i => (congrArg (fun A : FourMatrix => A i 0) hJinv).trans (hc i)⟩
  calc
    ηLorentzFour = (C*J).transpose * ηLorentzFour * (C*J) := by rw [hCJ,Matrix.transpose_one,one_mul,mul_one]
    _ = J.transpose * (C.transpose * ηLorentzFour * C) * J := by rw [Matrix.transpose_mul]; noncomm_ring
    _ = J.transpose * ηLorentzFour * J := by rw [hGram]

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.other_end_actual_normal_adapted_written_matrix
