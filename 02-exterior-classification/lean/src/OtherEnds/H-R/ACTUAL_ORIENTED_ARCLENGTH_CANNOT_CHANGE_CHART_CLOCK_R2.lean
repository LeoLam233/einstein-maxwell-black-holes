import TOD6_OTHER_END_ACTUAL_CORNER_ACTUAL_UNIT_ARCLENGTH_R3
import Mathlib.Analysis.Calculus.MeanValue
open Set Filter Function
open scoped Topology
namespace EMClassification

/-- An old unit-speed arc reaching a physical corner chart has its
exact local arclength clock fixed by the one-sided matching point.
The chart clock's derivative is known on the original arc only. -/
theorem other_end_actual_oriented_arc_matches_same_arclength_clock
    (A u : ℝ → ℝ) (a b σ : ℝ) (_hab : a < b)
    (hC : ContinuousOn (A ∘ u) (Icc a b))
    (hD : ∀ s ∈ Ioo a b, HasDerivAt (A ∘ u) σ s) :
    ∀ s ∈ Icc a b, A (u s) = A (u b) + σ*(s-b) := by
  intro s hs
  rcases lt_or_eq_of_le hs.2 with hb|hEq
  · obtain ⟨t,ht,hRate⟩ := exists_deriv_eq_slope (A ∘ u) hb
      (hC.mono (Icc_subset_Icc hs.1 le_rfl))
      (fun t ht => (hD t ⟨hs.1.trans_lt ht.1,ht.2⟩).differentiableAt.differentiableWithinAt)
    rw [(hD t ⟨hs.1.trans_lt ht.1,ht.2⟩).deriv] at hRate
    have hx := (eq_div_iff (sub_ne_zero.mpr hb.ne')).mp hRate
    change σ*(b-s) = A (u b)-A (u s) at hx
    linarith
  · subst s
    ring

/-- A smooth local inverse really extends the old oriented arc,
rather than merely supplying another curve through its limit. -/
theorem other_end_actual_corner_restart_clock_glues_on_same_open_germ
    (A u inv : ℝ → ℝ) (a b σ : ℝ) (hab : a < b)
    (hC : ContinuousOn (A ∘ u) (Icc a b))
    (hD : ∀ s ∈ Ioo a b, HasDerivAt (A ∘ u) σ s)
    (hInv : ∀ᶠ s in 𝓝[<] b, inv (A (u s)) = u s) :
    ∀ᶠ s in 𝓝[<] b, inv (A (u b)+σ*(s-b)) = u s := by
  have hd : ∀ᶠ s in 𝓝[<] b, s ∈ Icc a b := by
    filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hab), self_mem_nhdsWithin] with t ht htb
    exact ⟨ht.le,htb.le⟩
  filter_upwards [hd,hInv] with s hs h
  rw [←other_end_actual_oriented_arc_matches_same_arclength_clock A u a b σ hab hC hD s hs]
  exact h

end EMClassification
#print axioms EMClassification.other_end_actual_oriented_arc_matches_same_arclength_clock
#print axioms EMClassification.other_end_actual_corner_restart_clock_glues_on_same_open_germ
