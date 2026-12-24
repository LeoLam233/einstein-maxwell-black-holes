import integration_tod3.SpinCellPoincare
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-! C30R Appendix cube-averages, one axis. The grid cells are
actual disjoint intervals and the error of their actual averages
adds at exactly the square mesh-spacing scale. -/
namespace EMClassification.Tod3.SpinCompactness

open Set MeasureTheory
open scoped BigOperators

noncomputable section

def meshPoint (a h : ℝ) (i : ℕ) : ℝ := a+(i:ℝ)*h

def meshCell (a h : ℝ) (i : ℕ) : Set ℝ :=
  Ioc (meshPoint a h i) (meshPoint a h (i+1))

theorem mesh_order {a h : ℝ} (h0 : 0<h) : StrictMono (meshPoint a h) := by
  intro i j hlt
  unfold meshPoint
  have h := mul_lt_mul_of_pos_right (show (i:ℝ)<(j:ℝ) by exact_mod_cast hlt) h0
  linarith only [h]

theorem mesh_length (a h : ℝ) (i : ℕ) :
    meshPoint a h (i+1)-meshPoint a h i=h := by
  unfold meshPoint
  push_cast
  ring

theorem mesh_integral_add {a h : ℝ} (h0 : 0<h) {F : ℝ→ℝ} (c : Continuous F) (n : ℕ) :
    (∑ i ∈ Finset.range n,∫ y in meshCell a h i,F y)=∫ y in Ioc a (meshPoint a h n),F y := by
  induction n with
  | zero => simp [meshPoint]
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    have ak : a≤meshPoint a h k := by
      unfold meshPoint
      exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) h0.le)
    have bk : meshPoint a h k≤meshPoint a h (k+1) := (mesh_order (a:=a) h0 (Nat.lt_succ_self k)).le
    have ab := ak.trans bk
    have Q := intervalIntegral.integral_add_adjacent_intervals (μ:=volume)
      (c.intervalIntegrable a (meshPoint a h k)) (c.intervalIntegrable (meshPoint a h k) (meshPoint a h (k+1)))
    rw [intervalIntegral.integral_of_le ak,intervalIntegral.integral_of_le bk,intervalIntegral.integral_of_le ab] at Q
    exact Q

theorem actual_mesh_average_budget {a h : ℝ} (h0 : 0<h) {u du : ℝ→ℝ}
    (uc : Continuous du) (d : ∀ t,HasDerivAt u (du t) t) (n : ℕ) :
    (∑ i ∈ Finset.range n,∫ y in meshCell a h i,
      (u y-intervalAverage u (meshPoint a h i) (meshPoint a h (i+1)))^2)≤
      h^2*(∫ y in Ioc a (meshPoint a h n),du y^2) := by
  rw [←mesh_integral_add (a:=a) (F:=fun t=>du t^2) h0 (uc.pow 2) n,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have h := actual_cell_poincare (mesh_order (a:=a) h0 (Nat.lt_succ_self i)) uc d
  rw [mesh_length] at h
  exact h

def meshApprox (u : ℝ→ℝ) (a h : ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  ∑ i ∈ Finset.range n,
    (meshCell a h i).indicator (fun _=>intervalAverage u (meshPoint a h i) (meshPoint a h (i+1))) t

theorem mesh_approx_reads_true_average {a h : ℝ} (h0 : 0<h) {u : ℝ→ℝ}
    {n i : ℕ} (il : i<n) {t : ℝ} (it : t∈meshCell a h i) :
    meshApprox u a h n t=intervalAverage u (meshPoint a h i) (meshPoint a h (i+1)) := by
  unfold meshApprox
  rw [Finset.sum_eq_single i]
  · exact indicator_of_mem it _
  · intro j _ ne
    apply indicator_of_notMem
    intro jt
    rcases lt_or_gt_of_ne ne with ji|ij
    · exact (not_lt_of_ge (jt.2.trans ((mesh_order (a:=a) h0).monotone (Nat.succ_le_of_lt ji)))) it.1
    · exact (not_lt_of_ge (it.2.trans ((mesh_order (a:=a) h0).monotone (Nat.succ_le_of_lt ij)))) jt.1
  · intro h
    exact False.elim (h (Finset.mem_range.mpr il))

#print axioms mesh_integral_add
#print axioms actual_mesh_average_budget
#print axioms mesh_approx_reads_true_average

end
end EMClassification.Tod3.SpinCompactness
