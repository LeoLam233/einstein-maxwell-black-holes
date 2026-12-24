import TOD4_HORIZONTAL_HODGE_DENSITY_FRAME_R4
import TOD4_HORIZONTAL_CONTACT_ACTUAL_FIRST_NEAR_R2

/-! Recover the same physical dq² from the written inverse-space
matrix. This is the chart-conversion of the contact right-hand
side, not a replacement Euclidean source. -/
namespace EMClassification.Tod4
open Tod3.PairedGeometry Matrix
open scoped Matrix BigOperators
noncomputable section

theorem actualContact_writtenInverse_from_frame
    (h E : Matrix Ix3 Ix3 ℝ) (hE : IsUnit E.det) (hGram : E.transpose*h*E=1) :
    h⁻¹=E*E.transpose := by
  have r : h*(E*E.transpose)=1 := by
    have L : h*E=(E.transpose)⁻¹ := by
      calc
        _ = (E.transpose)⁻¹*(E.transpose*(h*E)) := by
          rw [←Matrix.mul_assoc,Matrix.nonsing_inv_mul _ (by rwa [Matrix.det_transpose]),Matrix.one_mul]
        _ = _ := by rw [show E.transpose*(h*E)=1 by simpa only [Matrix.mul_assoc] using hGram,Matrix.mul_one]
    rw [←Matrix.mul_assoc,L,Matrix.nonsing_inv_mul _ (by rwa [Matrix.det_transpose])]
  exact Matrix.inv_eq_right_inv r

theorem actualContact_writtenDq_square
    (h E : Matrix Ix3 Ix3 ℝ) (hE : IsUnit E.det) (hGram : E.transpose*h*E=1) (q : Ix3→ℝ) :
    sq3 (E.transpose *ᵥ q)=q ⬝ᵥ (h⁻¹ *ᵥ q) := by
  have hInv := actualContact_writtenInverse_from_frame h E hE hGram
  have hSq (v : Ix3→ℝ) : sq3 v=v ⬝ᵥ v := by
    simp [sq3,dot3,dotProduct,Fin.sum_univ_succ,add_assoc]
  rw [hSq,hInv,←Matrix.mulVec_mulVec,dotProduct_mulVec,←Matrix.mulVec_transpose]
  rw [Matrix.transpose_transpose,dotProduct_comm]

theorem actualContact_right_from_same_frame
    (h E : Matrix Ix3 Ix3 ℝ) (hE : IsUnit E.det) (hGram : E.transpose*h*E=1)
    (dq : Ix3→ℝ) (ρ C d : ℝ) (hρ : 0≤ρ)
    (hDiv : d≤C*sq3 (E.transpose *ᵥ dq)) :
    ρ*d≤∑ i : Ix3,(ρ*C*(h⁻¹ *ᵥ dq) i)*dq i := by
  have t := mul_le_mul_of_nonneg_left hDiv hρ
  rw [actualContact_writtenDq_square h E hE hGram dq] at t
  refine t.trans_eq ?_
  rw [dotProduct,Finset.mul_sum,Finset.mul_sum]
  exact Finset.sum_congr rfl (fun i _=>by ring)

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualContact_writtenInverse_from_frame
#print axioms EMClassification.Tod4.actualContact_writtenDq_square
#print axioms EMClassification.Tod4.actualContact_right_from_same_frame