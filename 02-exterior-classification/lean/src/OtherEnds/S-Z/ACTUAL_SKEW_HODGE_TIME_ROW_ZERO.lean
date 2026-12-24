import TOD4_LORENTZ_HODGE_SQUARE_R6
open scoped Matrix
namespace EMClassification.Tod4

/-- For the same oriented Lorentz frame a two-form is determined by
its time row and the time row of its actual Hodge dual. This is used
for the limiting Killing two-form at a noncoalescing corner. -/
theorem other_end_actual_skew_hodge_time_rows_determine_zero
    (F : FourMatrix) (s : ℝ) (hs : s ≠ 0)
    (hSkew : ∀ i j, F i j = -F j i)
    (hF : ∀ i, F 0 i = 0)
    (hDual : ∀ i, physicalPointDual ηLorentzFour F s 0 i = 0) : F = 0 := by
  let E : Fin 3 → ℝ := ![F 0 1,F 0 2,F 0 3]
  let B : Fin 3 → ℝ := ![F 2 3,F 3 1,F 1 2]
  have hForm : F = orthoEM2 E B := orthoEM2_general_skew F hSkew
  have hStar := actualHodge_flat_electric_magnetic E B s
  have hEl (i : Fin 3) : E i = 0 := by
    fin_cases i <;> simp [E,hF]
  have hMag (i : Fin 3) : B i = 0 := by
    have hj := hDual i.succ
    rw [hForm,hStar,Matrix.smul_apply,smul_eq_mul] at hj
    have hb := (mul_eq_zero.mp hj).resolve_left hs
    fin_cases i <;> simpa [orthoEM2] using hb
  rw [hForm]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [orthoEM2,hEl,hMag]

end EMClassification.Tod4
#print axioms EMClassification.Tod4.other_end_actual_skew_hodge_time_rows_determine_zero
