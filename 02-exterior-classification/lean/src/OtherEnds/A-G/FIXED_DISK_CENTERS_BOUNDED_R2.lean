import TOD6_OTHER_END_FINITE_PROJECTION_NO_DISJOINT_DISKS
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Tactic.Linarith
open Set Filter Function Metric MeasureTheory
open scoped Topology ENNReal
namespace EMClassification
noncomputable section
variable {Y : Type*} [NormedAddCommGroup Y] [MeasurableSpace Y] [BorelSpace Y]

theorem other_end_fixed_positive_projected_disks_bounded_centers
    (μ : Measure Y) (P : Set Y) (r : ℝ) (hr : 0 < r)
    (c : ℝ≥0∞) (hc : c ≠ 0)
    (hBall : ∀ y : Y, c ≤ μ (ball y r)) (hμ : μ P < ∞) :
    ∃ R : ℝ, ∀ y : Y, ball y r ⊆ P → ‖y‖ ≤ R := by
  by_contra! hUnb
  choose a haP ha using hUnb
  let z : ℕ → Y := Nat.rec (a 0) (fun _ x => a (‖x‖ + 2*r))
  have hSep (n : ℕ) : ‖z n‖ + 2*r < ‖z (n+1)‖ := ha _
  have hzP (n : ℕ) : ball (z n) r ⊆ P := by
    cases n with
    | zero => exact haP 0
    | succ n => exact haP (‖z n‖+2*r)
  have hM : Monotone (fun n => ‖z n‖) := monotone_nat_of_le_succ (fun n => by linarith [hSep n])
  have hDis' : ∀ n m : ℕ, n < m → Disjoint (ball (z n) r) (ball (z m) r) := by
    intro n m hnm
    refine disjoint_left.mpr ?_
    intro w hn hm
    have hStop := (hSep n).trans_le (hM (Nat.succ_le_of_lt hnm))
    have hn' := Metric.mem_ball.mp hn
    have hm' := Metric.mem_ball.mp hm
    have hT := dist_triangle (z m) w (z n)
    have hT' := dist_triangle (z m) (z n) (0:Y)
    rw [dist_comm (z m) w] at hT
    rw [dist_zero_right,dist_zero_right] at hT'
    linarith
  have hDis : Pairwise (Disjoint on fun n => ball (z n) r) := by
    intro n m hn
    rcases lt_or_gt_of_ne hn with h|h
    · exact hDis' n m h
    · exact (hDis' m n h).symm
  exact other_end_finite_projection_excludes_disjoint_fixed_area_disks μ P (fun n => ball (z n) r)
    hμ hzP (fun _ => measurableSet_ball) hDis c hc (fun n => hBall (z n))

end
end EMClassification
#print axioms EMClassification.other_end_fixed_positive_projected_disks_bounded_centers