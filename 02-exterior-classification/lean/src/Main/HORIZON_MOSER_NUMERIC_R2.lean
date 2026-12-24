import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

open Set Filter Function
open scoped BigOperators Topology
namespace EMClassification

/-- The exact numerical series controlling the original Moser
iteration with p_j=2·3^j and dyadically shrinking balls. -/
theorem horizon_moser_log_series : Summable (fun j : ℕ => (1+(j:ℝ)) * (1/3:ℝ)^j) := by
  have hp (j : ℕ) : 1+(j:ℝ) ≤ (2:ℝ)^j := by
    induction j with
    | zero => norm_num
    | succ j ih =>
      rw [Nat.cast_succ,pow_succ]
      linarith only [ih,show 0 ≤ (j:ℝ) by positivity]
  apply Summable.of_nonneg_of_le (fun j => by positivity) _
    (summable_geometric_of_lt_one (show (0:ℝ) ≤ 2/3 by norm_num) (by norm_num))
  intro j
  rw [show (2/3:ℝ)^j = (2:ℝ)^j*(1/3:ℝ)^j by rw [← mul_pow]; norm_num]
  exact mul_le_mul_of_nonneg_right (hp j) (pow_nonneg (by norm_num) _)

theorem horizon_moser_discrete_bound (a e : ℕ → ℝ)
    (ha : ∀ j, 0 < a j) (he : ∀ j, 0 ≤ e j) (hs : Summable e)
    (hstep : ∀ j, a (j+1) ≤ Real.exp (e j) * a j) :
    ∀ j, a j ≤ Real.exp (∑' j, e j) * a 0 := by
  have h (n : ℕ) : a n ≤ Real.exp (∑ j ∈ Finset.range n, e j) * a 0 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ,Real.exp_add]
      calc
        a (n+1) ≤ Real.exp (e n) * a n := hstep n
        _ ≤ Real.exp (e n) * (Real.exp (∑ j ∈ Finset.range n, e j) * a 0) :=
          mul_le_mul_of_nonneg_left ih (Real.exp_nonneg _)
        _ = (Real.exp (∑ j ∈ Finset.range n, e j) * Real.exp (e n)) * a 0 := by ring
  intro n
  exact (h n).trans (mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (hs.sum_le_tsum _ (fun j _ => he j))) (ha 0).le)

end EMClassification
#print axioms EMClassification.horizon_moser_log_series
#print axioms EMClassification.horizon_moser_discrete_bound
