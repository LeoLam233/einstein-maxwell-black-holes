import Mathlib.Data.Matrix.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

open scoped BigOperators
namespace EMClassification

/-- Entrywise coercivity in actual orthonormal Lorentz frames.
The hypotheses are precisely the timelike component of the inverse
Lorentz relation and the squared lengths of the four columns. -/
theorem horizon_lorentz_matrix_entry_bound
    (A : Fin 4 → Fin 4 → ℝ)
    (hRow : (∑ i : Fin 3, A 0 i.succ ^ 2) = A 0 0 ^ 2 - 1)
    (hCol : ∀ j : Fin 4,
      (∑ i : Fin 3, A i.succ j ^ 2) =
        A 0 j ^ 2 + if j = 0 then -1 else 1) :
    ∀ i j, |A i j| ≤ |A 0 0| + 1 := by
  have hR (j : Fin 4) : A 0 j ^ 2 ≤ A 0 0 ^ 2 := by
    refine Fin.cases ?_ (fun k => ?_) j
    · exact le_rfl
    · have h := Finset.single_le_sum (f:=fun k : Fin 3 => A 0 k.succ ^ 2)
        (fun k _ => sq_nonneg (A 0 k.succ)) (Finset.mem_univ k)
      rw [hRow] at h
      linarith only [h]
  have hAll (i j : Fin 4) : A i j ^ 2 ≤ A 0 0 ^ 2 + 1 := by
    refine Fin.cases ?_ (fun k => ?_) i
    · linarith only [hR j]
    · have h := Finset.single_le_sum (f:=fun k : Fin 3 => A k.succ j ^ 2)
        (fun k _ => sq_nonneg (A k.succ j)) (Finset.mem_univ k)
      rw [hCol] at h
      split_ifs at h <;> linarith only [h,hR j]
  intro i j
  have h0 := hAll i j
  rw [← sq_abs (A i j),← sq_abs (A 0 0)] at h0
  by_contra h
  have hp := sub_pos.mpr (lt_of_not_ge h)
  have hmul := mul_pos hp
    (show 0 < |A i j| + (|A 0 0|+1) by positivity)
  nlinarith only [hmul,h0,abs_nonneg (A 0 0)]

end EMClassification
#print axioms EMClassification.horizon_lorentz_matrix_entry_bound

