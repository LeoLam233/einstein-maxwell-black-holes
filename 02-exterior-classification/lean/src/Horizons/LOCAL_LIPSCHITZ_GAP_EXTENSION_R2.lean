import TOD6_HORIZON_LOG_LIPSCHITZ_WEIGHT
import Mathlib.Topology.MetricSpace.Lipschitz

open Set Function Metric
namespace EMClassification
noncomputable section
variable {X : Type*} [PseudoMetricSpace X]

theorem horizon_positive_part_lipschitz
    (z : X → ℝ) {C : NNReal} (hz : LipschitzWith C z) :
    LipschitzWith C (fun x => max 0 (z x)) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have h := (horizon_positive_part_weight_lipschitz z hz).dist_le_mul x y
  simpa only [Real.dist_eq,add_sub_add_left_eq_sub] using h

theorem horizon_lipschitz_const_sub
    (f : X → ℝ) (B : ℝ) {C : NNReal} (hf : LipschitzWith C f) :
    LipschitzWith C (fun x => B-f x) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [Real.dist_eq,show (B-f x)-(B-f y) = -(f x-f y) by ring,abs_neg]
  simpa only [Real.dist_eq] using hf.dist_le_mul x y

/-- Preserve the actual local nonnegative gap exactly and obtain a
globally bounded Lipschitz representative only to admit compact
tests. No weak differential equation is extended outside the chart. -/
theorem horizon_bounded_real_lipschitz_extension
    {K : Set X} {v : X → ℝ} {C : NNReal} (hv : LipschitzOnWith C v K)
    {B : ℝ} (hB : 0 ≤ B) (hRange : ∀ x ∈ K, v x ∈ Icc 0 B) :
    ∃ V : X → ℝ, LipschitzWith C V ∧ EqOn V v K ∧ ∀ x, V x ∈ Icc 0 B := by
  obtain ⟨w,hw,hEq⟩ := hv.extend_real
  let W := fun x => max 0 (w x)
  let V := fun x => B-max 0 (B-W x)
  have hW : LipschitzWith C W := horizon_positive_part_lipschitz w hw
  have hV : LipschitzWith C V :=
    horizon_lipschitz_const_sub _ B (horizon_positive_part_lipschitz _
      (horizon_lipschitz_const_sub W B hW))
  have hRead (x : X) : V x = min B (W x) := by
    by_cases h : W x ≤ B
    · simp only [V,min_eq_right h,max_eq_right (sub_nonneg.mpr h)]
      ring
    · have hh : B ≤ W x := (le_of_not_ge h)
      simp only [V,min_eq_left hh,max_eq_left (sub_nonpos.mpr hh),sub_zero]
  refine ⟨V,hV,?_,?_⟩
  · intro x hx
    rw [hRead,show W x = v x by change max 0 (w x) = _; rw [← hEq hx,max_eq_right (hRange x hx).1],
      min_eq_right (hRange x hx).2]
  · intro x
    rw [hRead]
    exact ⟨le_min hB (le_max_left _ _),min_le_left _ _⟩

end
end EMClassification
#print axioms EMClassification.horizon_positive_part_lipschitz
#print axioms EMClassification.horizon_lipschitz_const_sub
#print axioms EMClassification.horizon_bounded_real_lipschitz_extension