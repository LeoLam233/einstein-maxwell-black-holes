import TOD6_OTHER_END_ACTUAL_SWITCHED_PAIRING_NO_JUMP_COST_R3
import Mathlib.Analysis.Calculus.MeanValue
open Set
namespace EMClassification

/-- Along a projected radius, exact derivatives on each of the two
smooth continuations give one common bound for the actual switched
pairing, without differentiating the switch or counting switches. -/
theorem other_end_actual_two_smooth_pairing_jets_pay_switched_speed
    (a b L : ℝ) (phase f g : ℝ → ℝ)
    (hPhase : ContinuousOn phase (Icc a b))
    (hCompat : ∀ t ∈ Icc a b, phase t = 0 → f t = g t)
    (hF : ∀ t ∈ Icc a b, ∃ v, HasDerivAt f v t ∧ |v| ≤ L)
    (hG : ∀ t ∈ Icc a b, ∃ v, HasDerivAt g v t ∧ |v| ≤ L) :
    ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t →
      |(if 0 ≤ phase t then f t else g t)-(if 0 ≤ phase s then f s else g s)| ≤ L*(t-s) := by
  intro s hs t ht hst
  have hSub : Icc s t ⊆ Icc a b := Icc_subset_Icc hs.1 ht.2
  have hLip (w : ℝ → ℝ) (hw : ∀ r ∈ Icc a b, ∃ v, HasDerivAt w v r ∧ |v| ≤ L) :
      ∀ u ∈ Icc s t, ∀ v ∈ Icc s t, u ≤ v → |w v-w u| ≤ L*(v-u) := by
    intro u hu v hv huv
    have hDer (r : ℝ) (hr : r ∈ Icc s t) : DifferentiableAt ℝ w r :=
      ((hw r (hSub hr)).choose_spec.1).differentiableAt
    have hBound (r : ℝ) (hr : r ∈ Icc s t) : ‖deriv w r‖ ≤ L := by
      obtain ⟨p,hp,hpB⟩ := hw r (hSub hr)
      simpa only [Real.norm_eq_abs,hp.deriv] using hpB
    have h := Convex.norm_image_sub_le_of_norm_deriv_le hDer hBound (convex_Icc s t) hu hv
    simpa only [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr huv)] using h
  exact other_end_actual_switched_pairing_no_jump_cost s t L hst phase f g
    (hPhase.mono hSub) (fun x hx => hCompat x (hSub hx)) (hLip f hF) (hLip g hG)

end EMClassification
#print axioms EMClassification.other_end_actual_two_smooth_pairing_jets_pay_switched_speed
