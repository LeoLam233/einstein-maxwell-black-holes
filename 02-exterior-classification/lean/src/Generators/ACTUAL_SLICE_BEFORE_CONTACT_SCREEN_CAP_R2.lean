import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.Normed.Module.Basic

open Set
namespace EMClassification

/-- Before central contact the exact signed screen coefficient cannot
    become negative. The nonnegative accumulated height then bounds
    the real screen displacement by its starting radius. -/
theorem horizon_actual_slice_before_contact_screen_cap
    {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    (e : B) (he : ‖e‖ = 1) (β : ℝ → B) (R : ℝ → ℝ)
    {a b m : ℝ} (_hab : a ≤ b) (hm : 0 < m)
    (hR : ContinuousOn R (Icc a b)) (hRa : R a = m)
    (hRup : ∀ t ∈ Icc a b, R t ≤ m)
    (hβ : ∀ t ∈ Icc a b, β t = R t • e)
    (hNo : ∀ t ∈ Icc a b, β t ≠ 0) :
    ∀ t ∈ Icc a b, 0 < R t ∧ ‖β t‖ ≤ m := by
  intro t ht
  have hp : 0 < R t := by
    by_contra! hn
    have hh : 0 ∈ Icc (R t) (R a) := ⟨hn, by rw [hRa]; exact hm.le⟩
    obtain ⟨s,hs,h0⟩ := intermediate_value_Icc' ht.1
      (hR.mono (Icc_subset_Icc_right ht.2)) hh
    have hs' := Icc_subset_Icc_right ht.2 hs
    exact hNo s hs' (by rw [hβ s hs',h0,zero_smul])
  refine ⟨hp,?_⟩
  rw [hβ t ht, norm_smul, Real.norm_eq_abs,abs_of_pos hp,he,mul_one]
  exact hRup t ht

end EMClassification
#print axioms EMClassification.horizon_actual_slice_before_contact_screen_cap