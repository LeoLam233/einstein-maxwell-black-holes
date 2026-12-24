import TOD6_OTHER_END_ACTUAL_NATIVE_OPPOSITE_NULL_ROWS_EXACT_INWARD_PRESSURE_R2
import TOD6_OTHER_END_ACTUAL_PHYSICAL_POINT_DUAL_ALTERNATING_R2
import TOD6_OTHER_END_ACTUAL_NATIVE_RAISED_TIME_ROW_SMOOTH_R6

open Set Filter Function Matrix
open scoped Matrix BigOperators
namespace EMClassification
open Tod4
noncomputable section

/-- Both actual raised time-row observables read the same inward
pressure on the lower and upper active corner face. Their signs are
the signed physical eigenvalues. -/
theorem other_end_actual_original_and_dual_raised_time_rows_pay_same_inward_pressures
    (h : Matrix Ix3 Ix3 ℝ) (F : FourMatrix) (s a b : ℝ)
    (hh : IsUnit h.det) (hSym : ∀ i j, h i j = h j i)
    (hF : ∀ i j, F i j = -F j i) (v w : Ix3 → ℝ) :
    let G := otherEndNormalCutBlock h
    let D := physicalPointDual G F s
    let k : Ix4 → ℝ := Fin.cases (1:ℝ) v
    let l : Ix4 → ℝ := Fin.cases (1:ℝ) w
    (∀ j, ∑ i, k i*F i j = a*(∑ i, k i*G i j)) →
    (∀ j, ∑ i, l i*F i j = (-a)*(∑ i, l i*G i j)) →
    (∀ j, ∑ i, k i*D i j = b*(∑ i, k i*G i j)) →
    (∀ j, ∑ i, l i*D i j = (-b)*(∑ i, l i*G i j)) →
    let U := fun i => otherEndNativeRaisedTimeRow s false i (G,F)
    let U' := fun i => otherEndNativeRaisedTimeRow s true i (G,F)
    (∑ i : Ix3, ∑ j : Ix3, U i*(-v j)*h i j) = -a ∧
    (∑ i : Ix3, ∑ j : Ix3, U i*w j*h i j) = -a ∧
    (∑ i : Ix3, ∑ j : Ix3, U' i*(-v j)*h i j) = -b ∧
    (∑ i : Ix3, ∑ j : Ix3, U' i*w j*h i j) = -b := by
  intro G D k l hv hw hdv hdw U U'
  have hI : G⁻¹ = otherEndNormalCutBlock h⁻¹ :=
    other_end_normal_cut_block_inverse_reads_same_spatial_inverse h hh
  have hU : U = h⁻¹ *ᵥ (fun i : Ix3 => F 0 i.succ) := by
    funext i
    change (∑ j : Ix3, G⁻¹ i.succ j.succ * F 0 j.succ) = _
    rw [hI]
    rfl
  have hU' : U' = h⁻¹ *ᵥ (fun i : Ix3 => D 0 i.succ) := by
    funext i
    change (∑ j : Ix3, G⁻¹ i.succ j.succ * D 0 j.succ) = _
    rw [hI]
    rfl
  obtain ⟨hL,hR⟩ := other_end_actual_native_opposite_null_rows_give_one_inward_pressure
    h F a hh hSym hF v w hv hw
  obtain ⟨hLs,hRs⟩ := other_end_actual_native_opposite_null_rows_give_one_inward_pressure
    h D b hh hSym (other_end_actual_physical_point_dual_is_alternating G F s) v w hdv hdw
  rw [hU,hU']
  exact ⟨hL,hR,hLs,hRs⟩

end
end EMClassification
#print axioms EMClassification.other_end_actual_original_and_dual_raised_time_rows_pay_same_inward_pressures