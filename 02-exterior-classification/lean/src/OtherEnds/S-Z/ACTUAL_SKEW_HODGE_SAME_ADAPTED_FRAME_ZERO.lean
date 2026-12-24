import TOD6_OTHER_END_ACTUAL_SKEW_HODGE_TIME_ROW_ZERO
import TOD4_HODGE_ALL_SLOT_COVARIANCE_R2
open scoped Matrix BigOperators
namespace EMClassification.Tod4
noncomputable section

/-- Contraction with the real time column of a Lorentz frame detects
the entire skew tensor when it also annihilates the same actual dual. -/
theorem other_end_actual_same_adapted_time_column_detects_skew_and_dual
    (g F J : FourMatrix) (s : ℝ) (hs : s = 1 ∨ s = -1)
    (hJ : IsUnit J.det) (hMet : g = J.transpose * ηLorentzFour * J)
    (hSkew : ∀ i j, F i j = -F j i)
    (hF : ∀ j, ∑ i, J⁻¹ i 0 * F i j = 0)
    (hStar : ∀ j, ∑ i, J⁻¹ i 0 * physicalPointDual g F s i j = 0) : F = 0 := by
  let Q := J⁻¹
  let F₀ := Q.transpose * F * Q
  have hQJ : Q * J = 1 := Matrix.nonsing_inv_mul J hJ
  have hQt : J.transpose * Q.transpose = 1 := by
    simpa only [Matrix.transpose_mul,Matrix.transpose_one] using congrArg Matrix.transpose hQJ
  have hForm : F = J.transpose * F₀ * J := by
    calc
      _ = (J.transpose * Q.transpose) * F * (Q * J) := by rw [hQt,hQJ,one_mul,mul_one]
      _ = _ := by unfold F₀; noncomm_ring
  have hFt : F.transpose = -F := by ext i j; exact hSkew j i
  have hF₀t : F₀.transpose = -F₀ := by
    unfold F₀
    rw [Matrix.transpose_mul,Matrix.transpose_mul,Matrix.transpose_transpose,hFt]
    noncomm_ring
  have hF₀ (i j : Ix4) : F₀ i j = -F₀ j i := congrArg (fun A : FourMatrix => A j i) hF₀t
  have hη : ηLorentzFour.det < 0 := by rw [ηLorentzFour_det]; norm_num
  have hg : g.det < 0 := by
    rw [hMet]
    exact lorentzMetric_det_negative _ _ hη hJ.ne_zero
  let t := s * (if 0 < J.det then 1 else -1)
  have ht : t = 1 ∨ t = -1 := by
    rcases hs with h|h <;> by_cases hJp : 0 < J.det <;> simp [t,h,hJp]
  have hSign : 0 < s*t*J.det := by
    have hJneg (h : ¬ 0 < J.det) : J.det < 0 := lt_of_le_of_ne (le_of_not_gt h) hJ.ne_zero
    rcases hs with h|h <;> by_cases hJp : 0 < J.det <;>
      simp [t,h,hJp,hJneg]
  have hCov := physicalPointDual_covariant ηLorentzFour g F₀ F J s t hs ht hη hg hMet hForm hSign
  have hRow (A : FourMatrix) (hA : ∀ j, ∑ i, Q i 0 * A i j = 0) :
      ∀ j, (Q.transpose * A * Q) 0 j = 0 := by
    intro j
    simp only [Matrix.mul_apply,Matrix.transpose_apply,hA,zero_mul,Finset.sum_const_zero]
  have hOne : ∀ j, F₀ 0 j = 0 := hRow F hF
  have hTwo' : Q.transpose * physicalPointDual g F s * Q = physicalPointDual ηLorentzFour F₀ t := by
    rw [hCov]
    calc
      _ = (Q.transpose * J.transpose) * physicalPointDual ηLorentzFour F₀ t * (J * Q) := by noncomm_ring
      _ = _ := by
        have hJQ : J * Q = 1 := Matrix.mul_nonsing_inv J hJ
        have hQJt : Q.transpose * J.transpose = 1 := by
          simpa only [Matrix.transpose_mul,Matrix.transpose_one] using congrArg Matrix.transpose hJQ
        rw [hQJt,hJQ,one_mul,mul_one]
  have hTwo : ∀ j, physicalPointDual ηLorentzFour F₀ t 0 j = 0 := by
    rw [←hTwo']
    exact hRow _ hStar
  have hZero := other_end_actual_skew_hodge_time_rows_determine_zero F₀ t
    (ht.elim (fun h => h.symm ▸ one_ne_zero) (fun h => h.symm ▸ neg_ne_zero.mpr one_ne_zero)) hF₀ hOne hTwo
  rw [hForm,hZero,mul_zero,zero_mul]

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.other_end_actual_same_adapted_time_column_detects_skew_and_dual
