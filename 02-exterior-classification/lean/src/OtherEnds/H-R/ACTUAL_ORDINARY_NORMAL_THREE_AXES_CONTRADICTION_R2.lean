import NULL_AREA_RESTRICTED_LABEL_JET_R3
import Mathlib.Tactic.Linarith
open Set Filter Function
open scoped Topology
namespace EMClassification
noncomputable section

/-- Three simultaneous small pairings in the true Euclidean end frame
cannot describe a unit normal on a distant ordinary sheet. -/
theorem other_end_original_unit_normal_not_all_three_small
    (v : SpaceModel) (hv : 3/4 ≤ ‖v‖^2)
    (h : ∀ i : Fin 3, |v i| ≤ 1/3) : False := by
  have hS : ‖v‖^2 ≤ 1/3 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    have h1 (i : Fin 3) : v i ^ 2 ≤ (1/3:ℝ)^2 := by
      rw [← sq_abs (v i)]
      exact pow_le_pow_left₀ (abs_nonneg _) (h i) _
    calc
      _ ≤ ∑ _ : Fin 3, (1/3:ℝ)^2 := Finset.sum_le_sum (fun i _ => h1 i)
      _ = 1/3 := by norm_num
  linarith

end
end EMClassification
#print axioms EMClassification.other_end_original_unit_normal_not_all_three_small


