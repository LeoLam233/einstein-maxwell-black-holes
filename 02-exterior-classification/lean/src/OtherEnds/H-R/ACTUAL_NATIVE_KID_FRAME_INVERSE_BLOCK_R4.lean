import TOD6_OTHER_END_ACTUAL_NATIVE_KID_FRAME_METRIC_BLOCK
open scoped Matrix BigOperators
namespace EMClassification

/-- Raising both lower slots in the actual cut frame uses the same
physical inverse h and never changes the sign of the time slot. -/
theorem other_end_normal_cut_block_inverse_reads_same_spatial_inverse
    (A : Matrix Ix3 Ix3 ℝ) (hA : IsUnit A.det) :
    (otherEndNormalCutBlock A)⁻¹ = otherEndNormalCutBlock A⁻¹ := by
  let G := otherEndNormalCutBlock A
  let V := otherEndNormalCutBlock A⁻¹
  have hGV : G*V = 1 := by
    ext i j
    rw [Matrix.mul_apply,Fin.sum_univ_succ]
    refine Fin.cases ?_ (fun i' => ?_) i
    · refine Fin.cases ?_ (fun j' => ?_) j
      · simp [G,V,otherEndNormalCutBlock]
      · simp [G,V,otherEndNormalCutBlock,(Fin.succ_ne_zero j').symm]
    · refine Fin.cases ?_ (fun j' => ?_) j
      · simp [G,V,otherEndNormalCutBlock]
      · have h := congrArg (fun B : Matrix Ix3 Ix3 ℝ => B i' j') (Matrix.mul_nonsing_inv A hA)
        simpa [G,V,otherEndNormalCutBlock,Matrix.one_apply,Matrix.mul_apply] using h
  have hG : IsUnit G.det := by
    apply isUnit_iff_ne_zero.mpr
    intro h
    have hd := congrArg Matrix.det hGV
    rw [Matrix.det_mul,h,zero_mul,Matrix.det_one] at hd
    norm_num at hd
  calc
    G⁻¹ = G⁻¹*(G*V) := by rw [hGV,mul_one]
    _ = V := by rw [←mul_assoc,Matrix.nonsing_inv_mul G hG,one_mul]

end EMClassification
#print axioms EMClassification.other_end_normal_cut_block_inverse_reads_same_spatial_inverse
