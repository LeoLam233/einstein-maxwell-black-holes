import Mathlib.Tactic.Linarith
import TOD6_OTHER_END_ACTUAL_DISK_PAIRING_BARRIER_NO_FIRST_DROP
open Set Filter Function
open scoped Topology
namespace EMClassification

/-- A prefix approaching a stopping time still has a uniform inward
reserve, not just pointwise positivity. This is the margin used at the
same-label endpoint to restart the original projected radius. -/
theorem other_end_actual_open_prefix_keeps_quantitative_pairing_reserve
    (f : ℝ → ℝ) (b a C : ℝ) (hC : 0 ≤ C)
    (hf : ContinuousOn f (Ico 0 b)) (hStart : a+C*b < f 0)
    (hLocal : ∀ c ∈ Ico 0 b, (∀ t ∈ Icc 0 c, a ≤ f t) →
      ∀ t ∈ Icc 0 c, ∃ ε > 0, ∀ s ∈ Icc 0 c,
        |s-t| < ε → dist (f s) (f t) ≤ C*|s-t|) :
    ∀ t ∈ Ico 0 b, f 0 - C*b ≤ f t := by
  intro t ht
  have hfc : ContinuousOn f (Icc 0 t) := hf.mono (fun _ hu => ⟨hu.1,hu.2.trans_lt ht.2⟩)
  have hSmall : a+C*t < f 0 := by
    linarith only [hStart,mul_le_mul_of_nonneg_left ht.2.le hC]
  have hRes := other_end_actual_disk_pairing_barrier_cannot_first_drop f t a C ht.1 hC
    hfc hSmall (fun c hc hBound => hLocal c ⟨hc.1,hc.2.trans_lt ht.2⟩ hBound)
  have hPrice := other_end_actual_path_uniform_local_speed_gives_global_distance
    0 t C ht.1 f hfc (hLocal t ht (fun u hu => (hRes u hu).le))
  rw [Real.dist_eq,sub_zero] at hPrice
  have hPaid := hPrice.trans (mul_le_mul_of_nonneg_left ht.2.le hC)
  linarith only [(abs_le.mp hPaid).1]

end EMClassification
#print axioms EMClassification.other_end_actual_open_prefix_keeps_quantitative_pairing_reserve