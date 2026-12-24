import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith

open Set Filter
namespace EMClassification

/-- Continuous nonzero time component cannot switch sign along an
actual interval. Both endpoints are included. -/
theorem actual_interval_sign {a b t : ℝ} {h : ℝ → ℝ}
    (hc : ContinuousOn h (Icc a b))
    (hne : ∀ s ∈ Icc a b, h s ≠ 0) (ht : t ∈ Icc a b) (hneg : h t < 0) :
    ∀ r ∈ Icc a b, h r < 0 := by
  intro r hr
  by_contra! h
  obtain ⟨s,hs,h0⟩ := isPreconnected_Icc.intermediate_value ht hr hc
    (show (0:ℝ) ∈ Icc _ _ from ⟨hneg.le,h⟩)
  exact hne s hs h0

/-- First-exit version of the normal cone comparison. F is the
squared radial length; H is its endpoint velocity paired with the
time orientation. Strict negativity of F rules out H = 0, and a
strictly negative derivative only on the open cone already suffices.
No derivative is requested at an original endpoint. -/
theorem actual_future_barrier {a b : ℝ} {F H : ℝ → ℝ}
    (hf : ContinuousOn F (Icc a b)) (hh : ContinuousOn H (Icc a b))
    (h0 : F a < 0) (h1 : H a < 0)
    (hne : ∀ t ∈ Icc a b, F t < 0 → H t ≠ 0)
    (hd : ∀ t ∈ Ioo a b, F t < 0 → H t < 0 →
      ∃ d < 0, HasDerivAt F d t) :
    ∀ t ∈ Icc a b, F t < 0 ∧ H t < 0 := by
  let m := fun t => max (F t) (H t)
  have ha : m a < 0 := max_lt h0 h1
  let K := Icc a b ∩ m ⁻¹' Ici 0
  have he : K = (Icc a b ∩ F ⁻¹' Ici 0) ∪ (Icc a b ∩ H ⁻¹' Ici 0) := by
    ext s
    simp only [K,m,mem_inter_iff,mem_preimage,mem_Ici,le_max_iff,mem_union,and_or_left]
  have hc : IsClosed K := by
    rw [he]
    exact (hf.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici).union
      (hh.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici)
  have hk : IsCompact K := isCompact_Icc.of_isClosed_subset hc inter_subset_left
  intro t ht
  rw [← max_lt_iff]
  change m t < 0
  by_contra! ht0
  obtain ⟨r,hr,hmin⟩ := hk.exists_isMinOn (show K.Nonempty from ⟨t,ht,ht0⟩) continuousOn_id
  have hr0 : a < r := lt_of_le_of_ne hr.1.1 (fun e => (not_le_of_gt ha) (e.symm ▸ hr.2))
  have hsub : Icc a r ⊆ Icc a b := Icc_subset_Icc le_rfl hr.1.2
  have hinner (s : ℝ) (hs : s ∈ Ioo a r) : ∃ d < 0, HasDerivAt F d s := by
    have hsb : s ∈ Ioo a b := ⟨hs.1,hs.2.trans_le hr.1.2⟩
    have hms : m s < 0 := by
      by_contra! hn
      exact (not_le_of_gt hs.2) (hmin (show s ∈ K from ⟨Ioo_subset_Icc_self hsb,hn⟩))
    exact hd s hsb (lt_of_le_of_lt (le_max_left _ _) hms) (lt_of_le_of_lt (le_max_right _ _) hms)
  obtain ⟨s,hs,hder⟩ := exists_deriv_eq_slope F hr0 (hf.mono hsub)
    (fun s hs => by
      obtain ⟨_,_,h⟩ := hinner s hs
      exact h.differentiableAt.differentiableWithinAt)
  obtain ⟨d,hd,hD⟩ := hinner s hs
  rw [hD.deriv] at hder
  have hfneg : F r < 0 := by
    have h := (div_eq_iff (sub_pos.mpr hr0).ne').mp hder.symm
    linarith only [h0,h,mul_neg_of_neg_of_pos hd (sub_pos.mpr hr0)]
  have hhr : H r < 0 := by
    by_contra! h
    have hpos : 0 < H r := lt_of_le_of_ne h (hne r hr.1 hfneg).symm
    obtain ⟨u,hu,he⟩ := intermediate_value_Ioo hr0.le (hh.mono hsub)
      (show (0:ℝ) ∈ Ioo (H a) (H r) from ⟨h1,hpos⟩)
    have hum : 0 ≤ m u := he.ge.trans (le_max_right _ _)
    exact (not_le_of_gt hu.2) (hmin (show u ∈ K from ⟨hsub (Ioo_subset_Icc_self hu),hum⟩))
  exact (not_le_of_gt (max_lt hfneg hhr)) hr.2

end EMClassification
#print axioms EMClassification.actual_interval_sign
#print axioms EMClassification.actual_future_barrier
