import TOD4_HORIZONTAL_SHARP_ACTUAL_CONGRUENCE_R3

/-! The actual g# family is Lorentzian with an explicit real
frame. Positive scaling and a positive-determinant true rank map
preserve the original orientation and fix the exact density. -/
namespace EMClassification.Tod4
open Tod3.StationaryTransform
open scoped Matrix BigOperators
noncomputable section

theorem horizontalSharp_actual_determinant (g : R4) (T : V4) (ell A : ℝ)
    (hSym : g.transpose=g) (hQ : sharpQ ell (sharpNorm g T)≠0) :
    (horizontalSharpMetric g T ell A).det=
      A^4*((sharpQ ell (sharpNorm g T))⁻¹)^2*g.det := by
  rw [horizontalSharpMetric,horizontalSharp_metric_real_congruence g hSym T ell hQ,
    Matrix.det_smul,Fintype.card_fin,Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose,
    horizontalSharp_rank_det g T ell hQ]
  ring

theorem horizontalSharp_actual_negative_determinant (g : R4) (T : V4) (ell A : ℝ)
    (hSym : g.transpose=g) (hQ : 0<sharpQ ell (sharpNorm g T))
    (hA : 0<A) (hg : g.det<0) :
    (horizontalSharpMetric g T ell A).det<0 := by
  rw [horizontalSharp_actual_determinant g T ell A hSym hQ.ne']
  exact mul_neg_of_pos_of_neg (by positivity) hg

def horizontalSharpOrthonormalFrame (g J : R4) (T : V4) (ell A : ℝ) : R4 :=
  (Real.sqrt A)⁻¹ • ((horizontalSharpRankMap g T ell)⁻¹*J)

theorem horizontalSharp_actual_ortho_frame (g J η : R4) (T : V4) (ell A : ℝ)
    (hSym : g.transpose=g) (hQ : 0<sharpQ ell (sharpNorm g T)) (hA : 0<A)
    (hJ : J.transpose*g*J=η) :
    let E := horizontalSharpOrthonormalFrame g J T ell A
    E.transpose*horizontalSharpMetric g T ell A*E=η := by
  let W := horizontalSharpRankMap g T ell
  let E := horizontalSharpOrthonormalFrame g J T ell A
  let a := (Real.sqrt A)⁻¹
  have hW : IsUnit W.det := isUnit_iff_ne_zero.mpr
    ((horizontalSharp_rank_det g T ell hQ.ne') ▸ (inv_ne_zero hQ.ne'))
  have hE : W*E=a • J := by
    change W*(a • (W⁻¹*J))=a • J
    rw [Matrix.mul_smul,←Matrix.mul_assoc,Matrix.mul_nonsing_inv W hW,Matrix.one_mul]
  change E.transpose*horizontalSharpMetric g T ell A*E=η
  rw [horizontalSharpMetric,horizontalSharp_metric_real_congruence g hSym T ell hQ.ne']
  change E.transpose*(A • (W.transpose*g*W))*E=_
  rw [Matrix.mul_smul,Matrix.smul_mul]
  have hRe : E.transpose*(W.transpose*g*W)*E=(W*E).transpose*g*(W*E) := by
    rw [Matrix.transpose_mul]
    noncomm_ring
  rw [hRe,hE]
  simp only [Matrix.transpose_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,hJ]
  have hID : A*(a*a)=1 := by
    change A*((Real.sqrt A)⁻¹*(Real.sqrt A)⁻¹)=1
    rw [←pow_two,inv_pow,Real.sq_sqrt hA.le,mul_inv_cancel₀ hA.ne']
  rw [hID,one_smul]

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.horizontalSharp_actual_determinant
#print axioms EMClassification.Tod4.horizontalSharp_actual_negative_determinant
#print axioms EMClassification.Tod4.horizontalSharp_actual_ortho_frame