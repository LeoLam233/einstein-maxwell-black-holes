import TOD2_NORM_REAL_STATIONARY_FRAME_MATRIX_R4
import TOD2_NORM_TRUE_UNIT_SHIFT_FRAME_R4
import Mathlib.Tactic.Ring

/-! The actual normalized four-frame is positively oriented
relative to the normalized stationary Cartesian product.
The sign is fixed by the same b_z and positive Gram root. -/
namespace EMClassification
open Matrix
open scoped Matrix BigOperators
noncomputable section
set_option maxRecDepth 4400
set_option maxHeartbeats 3200000

theorem norm_actual_stationary_frame_determinant_reads_transverse
    (b Y : Fin 3→ℝ) (M : TransverseMatrix) :
    let e := normTransverseActualOrthoBasis b M
    (normOriginalStationaryFrameColumns Y (e 0) (e 1)).det=
      (!![Y 0,1,0;Y 1,0,1;Y 2,-(b 0/b 2),-(b 1/b 2)] : Matrix (Fin 3) (Fin 3) ℝ).det*M.det := by
  intro e
  let J := normOriginalStationaryFrameColumns Y (e 0) (e 1)
  have R : J.det= (!![Y 0,e 0 0,e 1 0;Y 1,e 0 1,e 1 1;Y 2,e 0 2,e 1 2] :
      Matrix (Fin 3) (Fin 3) ℝ).det := by
    rw [Matrix.det_succ_row_zero,Fin.sum_univ_succ,Fin.sum_univ_succ,
      Fin.sum_univ_succ,Fin.sum_univ_succ]
    simp [J,normOriginalStationaryFrameColumns]
    congr 1
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  change J.det=_
  rw [R,Matrix.det_fin_three,Matrix.det_fin_three,Matrix.det_fin_two]
  simp [e,normTransverseActualOrthoBasis,normTransverseActualHorizontal,Fin.sum_univ_succ]
  ring

theorem norm_actual_stationary_frame_positive_orientation
    (b Y : Fin 3→ℝ) (r s t β : ℝ)
    (hr : 0<r) (ht : 0<t) (hD : 0<r*t-s^2)
    (B : 0<b (2:Fin 3)) (hβ : 0<β) (bY : b ⬝ᵥ Y=β) :
    let M := normTransverseGramInverseRoot r s t
    let e := normTransverseActualOrthoBasis b M
    0<(normOriginalStationaryFrameColumns Y (e 0) (e 1)).det := by
  intro M e
  rw [norm_actual_stationary_frame_determinant_reads_transverse]
  rw [norm_transverse_raw_oriented_spatial_frame_det _ _ _ _ _ _ B.ne']
  have bY' : b 0*Y 0+b 1*Y 1+b 2*Y 2=β := by
    simpa [dotProduct,Fin.sum_univ_succ,add_assoc] using bY
  rw [bY']
  exact mul_pos (div_pos hβ B) (norm_transverse_Gram_inverseRoot_determinant_positive r s t hr ht hD).2

end
end EMClassification
#print axioms EMClassification.norm_actual_stationary_frame_determinant_reads_transverse
#print axioms EMClassification.norm_actual_stationary_frame_positive_orientation
