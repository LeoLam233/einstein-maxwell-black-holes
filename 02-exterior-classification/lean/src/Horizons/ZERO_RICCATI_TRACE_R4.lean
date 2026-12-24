import Mathlib.Data.Matrix.Mul
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Linarith

open scoped Matrix BigOperators
namespace EMClassification

/-- At zero expansion the actual Raychaudhuri identity pays for
both vanishing shear and vanishing null Ricci. No sign is discarded. -/
theorem horizon_zero_trace_riccati_forces_zero
    (S : Matrix (Fin 2) (Fin 2) ℝ) (r : ℝ)
    (hSym : ∀ i j, S i j = S j i)
    (hr : 0 ≤ r) (hR : 0 = -Matrix.trace (S*S) - r) :
    S = 0 ∧ r = 0 := by
  have hT : Matrix.trace (S*S) = ∑ i : Fin 2, ∑ j : Fin 2, (S i j)^2 := by
    unfold Matrix.trace
    apply Finset.sum_congr rfl
    intro i _
    change (S*S) i i = _
    rw [Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro j _
    rw [hSym j i, pow_two]
  have hN : 0 ≤ ∑ i : Fin 2, ∑ j : Fin 2, (S i j)^2 :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  rw [hT] at hR
  have h0 : (∑ i : Fin 2, ∑ j : Fin 2, (S i j)^2) = 0 := by linarith only [hr,hR,hN]
  refine ⟨?_,by linarith only [h0,hR]⟩
  ext i j
  have h₁ := Finset.single_le_sum (f:=fun k : Fin 2 => ∑ l : Fin 2, (S k l)^2)
    (fun k _ => Finset.sum_nonneg (fun l _ => sq_nonneg _)) (Finset.mem_univ i)
  have h₂ := Finset.single_le_sum (f:=fun l : Fin 2 => (S i l)^2)
    (fun l _ => sq_nonneg _) (Finset.mem_univ j)
  have hE : (S i j)^2 = 0 := le_antisymm ((h₂.trans h₁).trans_eq h0) (sq_nonneg _)
  change S i j = 0
  by_contra hn
  exact (sq_pos_of_ne_zero hn).ne' hE

end EMClassification
#print axioms EMClassification.horizon_zero_trace_riccati_forces_zero

