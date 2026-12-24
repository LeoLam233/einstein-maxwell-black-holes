import Mathlib.Analysis.Calculus.Deriv.MeanValue

open Set
namespace EMClassification

/-- Every piece of the same autonomous lifted slice ODE reads the
    original affine clock exactly, provided its rooted point is marked. -/
theorem horizon_actual_slice_integral_clock_reads_exactly
    {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    (f v : ℝ → (ℝ × B) × ℝ)
    {a b t₀ : ℝ} (ht₀ : t₀ ∈ Ioo a b) (h₀ : (f t₀).1.1 = t₀)
    (hD : ∀ t ∈ Ioo a b, HasDerivAt f (v t) t)
    (hRead : ∀ t ∈ Ioo a b, (v t).1.1 = 1) :
    ∀ t ∈ Ioo a b, (f t).1.1 = t := by
  let F := fun t => (f t).1.1
  have hFD (t : ℝ) (ht : t ∈ Ioo a b) : HasDerivAt F 1 t := by
    simpa only [F,hRead t ht] using (show HasDerivAt (fun t => (f t).1.1) (v t).1.1 t from (hD t ht).fst.fst)
  have hIncr {u w : ℝ} (hu : u ∈ Ioo a b) (hw : w ∈ Ioo a b) (huw : u < w) :
      F w-F u = w-u := by
    have hSub : Icc u w ⊆ Ioo a b := fun z hz => ⟨hu.1.trans_le hz.1,hz.2.trans_lt hw.2⟩
    obtain ⟨z,hz,h⟩ := exists_hasDerivAt_eq_slope F (fun _ => 1) huw
      (fun z hz => (hFD z (hSub hz)).continuousAt.continuousWithinAt)
      (fun z hz => hFD z (hSub (Ioo_subset_Icc_self hz)))
    simpa only [one_mul] using ((eq_div_iff (sub_ne_zero.mpr huw.ne')).mp h).symm
  intro t ht
  change F t = t
  have h0 : F t₀ = t₀ := h₀
  rcases lt_trichotomy t t₀ with hl|he|hr
  · have h := hIncr ht ht₀ hl
    linarith
  · rw [he,h0]
  · have h := hIncr ht₀ ht hr
    linarith

end EMClassification
#print axioms EMClassification.horizon_actual_slice_integral_clock_reads_exactly