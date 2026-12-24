import TOD6_OTHER_END_ACTUAL_NULL_PAIR_SAME_SCREEN_LINEAR_SPLIT_R2
import TOD6_OTHER_END_ACTUAL_NATIVE_LINEAR_EQUIV_COLUMN_MATRIX_R4
open scoped Matrix BigOperators
namespace EMClassification.Tod4
noncomputable section

private def firstTwoLastTwo : (Ix4 → ℝ) ≃ₗ[ℝ] ((ℝ × ℝ) × (Fin 2 → ℝ)) where
  toFun u := ((u 0,u 1),fun i => u i.succ.succ)
  invFun v := Fin.cases v.1.1 (Fin.cases v.1.2 v.2)
  left_inv u := by funext i; fin_cases i <;> rfl
  right_inv v := by apply Prod.ext rfl; funext i; fin_cases i <;> rfl
  map_add' a b := rfl
  map_smul' a b := rfl

/-- With the first two columns fixed to the true normalized nulls, the
other two columns come only from the original lifted lip tangent plane.
The resulting physical native matrix is genuinely invertible. -/
theorem other_end_actual_native_adapted_matrix_keeps_two_null_columns_and_same_screen
    {V Y : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup Y] [Module ℝ Y]
    (E : (Ix4 → ℝ) ≃ₗ[ℝ] V) (S : (Fin 2 → ℝ) ≃ₗ[ℝ] Y)
    (k l : V) (P : Y →ₗ[ℝ] V)
    (L : ((ℝ × ℝ) × Y) ≃ₗ[ℝ] V)
    (hL : ∀ (a b : ℝ) (y : Y), L ((a,b),y) = a • k + b • l + P y) :
    ∃ J : FourMatrix, IsUnit J.det ∧
      E (fun i => J i 0) = k ∧ E (fun i => J i 1) = l ∧
      (∀ j : Fin 2, ∃ y, E (fun i => J i j.succ.succ) = P y) := by
  let A := firstTwoLastTwo.trans ((LinearEquiv.prodCongr (LinearEquiv.refl ℝ (ℝ × ℝ)) S).trans (L.trans E.symm))
  let J : FourMatrix := fun i j => A (Pi.single j 1) i
  have hJ := other_end_actual_native_linear_equiv_column_matrix_is_invertible A
  have read (i : Ix4) :
      E (fun r => J r i) = L (((Pi.single i (1:ℝ) : Ix4 → ℝ) 0,(Pi.single i (1:ℝ) : Ix4 → ℝ) 1),
        S (fun j : Fin 2 => (Pi.single i (1:ℝ) : Ix4 → ℝ) j.succ.succ)) := by
    change E (E.symm _) = _
    rw [E.apply_symm_apply]
    rfl
  refine ⟨J,hJ,?_,?_,?_⟩
  · rw [read,hL]
    have hh : (fun j : Fin 2 => (Pi.single (0:Ix4) (1:ℝ) : Ix4 → ℝ) j.succ.succ) = 0 := by
      funext j; fin_cases j <;> simp
    rw [hh,map_zero,map_zero]
    simp
  · rw [read,hL]
    have hh : (fun j : Fin 2 => (Pi.single (1:Ix4) (1:ℝ) : Ix4 → ℝ) j.succ.succ) = 0 := by
      funext j; fin_cases j <;> simp
    rw [hh,map_zero,map_zero]
    simp
  · intro j
    refine ⟨S (fun n : Fin 2 => (Pi.single j.succ.succ (1:ℝ) : Ix4 → ℝ) n.succ.succ),?_⟩
    rw [read,hL]
    fin_cases j <;> simp

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.other_end_actual_native_adapted_matrix_keeps_two_null_columns_and_same_screen