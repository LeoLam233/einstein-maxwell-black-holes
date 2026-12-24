import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Order.Interval.Set.Basic

namespace EMClassification.AreaRecurrence
open scoped BigOperators

/-- Exact test polynomial in the source stationary recurrence:
    on a point where at most one translated test is nonzero,
    the controlled product cutoff equals the sum. -/
theorem recurrent_product_test_eq_sum
    {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℝ)
    (sep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → f i * f j = 0) :
    1 - ∏ i ∈ s, (1-f i) = ∑ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have prev : ∏ j ∈ s, (1-f j) = 1 - ∑ j ∈ s, f j := by
      have eq := ih (fun a ha b hb ab =>
        sep a (Finset.mem_insert_of_mem ha) b (Finset.mem_insert_of_mem hb) ab)
      linarith only [eq]
    have cross : f i * (∑ j ∈ s, f j) = 0 := by
      rw [Finset.mul_sum]
      apply Finset.sum_eq_zero
      intro j hj
      exact sep i (Finset.mem_insert_self i s) j (Finset.mem_insert_of_mem hj)
        (by intro h; exact hi (h.symm ▸ hj))
    rw [Finset.prod_insert hi,Finset.sum_insert hi,prev]
    nlinarith only [cross]

theorem recurrent_product_test_mem_Icc
    {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, f i ∈ Set.Icc (0:ℝ) 1) :
    1 - ∏ i ∈ s, (1-f i) ∈ Set.Icc (0:ℝ) 1 := by
  classical
  have hp (s : Finset ι) (hs : ∀ i ∈ s, f i ∈ Set.Icc (0:ℝ) 1) :
      (∏ i ∈ s, (1-f i)) ∈ Set.Icc (0:ℝ) 1 := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i B hi ih =>
      have hI := hs i (Finset.mem_insert_self i B)
      have hB := ih (fun j hj => hs j (Finset.mem_insert_of_mem hj))
      rw [Finset.prod_insert hi]
      refine ⟨mul_nonneg (sub_nonneg.mpr hI.2) hB.1,?_⟩
      simpa only [one_mul] using mul_le_mul (sub_le_self 1 hI.1) hB.2 hB.1
        (zero_le_one : (0:ℝ) ≤ 1)
  exact ⟨sub_nonneg.mpr (hp s hf).2,sub_le_self _ (hp s hf).1⟩

end EMClassification.AreaRecurrence

#print axioms EMClassification.AreaRecurrence.recurrent_product_test_eq_sum
#print axioms EMClassification.AreaRecurrence.recurrent_product_test_mem_Icc
