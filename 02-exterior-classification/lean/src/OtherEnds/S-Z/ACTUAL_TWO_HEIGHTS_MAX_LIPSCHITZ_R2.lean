import TOD6_OTHER_END_ACTUAL_TWO_AXIS_SLICE_MAX
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Tactic.Linarith
open Set Filter Function
namespace EMClassification
noncomputable section
variable {Y : Type*} [PseudoMetricSpace Y]

theorem other_end_two_actual_constraint_heights_max_lipschitz
    (A : Set Y) (f g : Y → ℝ) (K : NNReal)
    (hf : LipschitzOnWith K f A) (hg : LipschitzOnWith K g A) :
    LipschitzOnWith K (fun x => max (f x) (g x)) A := by
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  have hfxy := hf.dist_le_mul x hx y hy
  have hgxy := hg.dist_le_mul x hx y hy
  rw [Real.dist_eq,abs_le] at hfxy hgxy ⊢
  have hF (u v : ℝ) (h : u ≤ v) : u+(K:ℝ)*dist x y ≤ v+(K:ℝ)*dist x y := by linarith
  constructor
  · have h : max (f y) (g y) ≤ max (f x) (g x) + (K:ℝ)*dist x y := by
      apply max_le
      · exact (by linarith [hfxy.1] : f y ≤ f x + (K:ℝ)*dist x y).trans
          (hF _ _ (le_max_left _ _))
      · exact (by linarith [hgxy.1] : g y ≤ g x + (K:ℝ)*dist x y).trans
          (hF _ _ (le_max_right _ _))
    linarith
  · have h : max (f x) (g x) ≤ max (f y) (g y) + (K:ℝ)*dist x y := by
      apply max_le
      · exact (by linarith [hfxy.2] : f x ≤ f y + (K:ℝ)*dist x y).trans
          (hF _ _ (le_max_left _ _))
      · exact (by linarith [hgxy.2] : g x ≤ g y + (K:ℝ)*dist x y).trans
          (hF _ _ (le_max_right _ _))
    linarith

end
end EMClassification
#print axioms EMClassification.other_end_two_actual_constraint_heights_max_lipschitz