import TOD2_WEDGE_ORIGINAL_ACTUAL_TWO_AXIS_GRAPHS_R2
open Set
namespace EMClassification

/-- This sign computation does not require special null-coordinate
forms t±h(t). It uses positive vertical pressure in the one fixed
projected product and identifies both the open and closed sides. -/
theorem other_end_two_actual_monotone_vertical_constraints_exact_quadrant
    (f g : ℝ → ℝ) (lo hi a b t : ℝ)
    (hf : ContinuousOn f (Icc lo hi)) (hg : ContinuousOn g (Icc lo hi))
    (df : ∀ z ∈ interior (Icc lo hi), ∃ d, HasDerivAt f d z ∧ 0 < d)
    (dg : ∀ z ∈ interior (Icc lo hi), ∃ d, HasDerivAt g d z ∧ 0 < d)
    (ha : a ∈ Icc lo hi) (hb : b ∈ Icc lo hi) (ht : t ∈ Icc lo hi)
    (hA : f a = 0) (hB : g b = 0) :
    (0 < f t ∧ 0 < g t ↔ max a b < t) ∧
      (0 ≤ f t ∧ 0 ≤ g t ↔ max a b ≤ t) := by
  have mf := strictMonoOn_of_deriv_pos (convex_Icc lo hi) hf (fun z hz => by
    obtain ⟨d,hd,hp⟩ := df z hz
    rwa [hd.deriv])
  have mg := strictMonoOn_of_deriv_pos (convex_Icc lo hi) hg (fun z hz => by
    obtain ⟨d,hd,hp⟩ := dg z hz
    rwa [hd.deriv])
  rw [max_lt_iff,max_le_iff]
  constructor
  · constructor
    · rintro ⟨p,q⟩
      exact ⟨(mf.lt_iff_lt ha ht).mp (hA ▸ p),(mg.lt_iff_lt hb ht).mp (hB ▸ q)⟩
    · rintro ⟨p,q⟩
      exact ⟨hA ▸ (mf ha ht p),hB ▸ (mg hb ht q)⟩
  · constructor
    · rintro ⟨p,q⟩
      exact ⟨(mf.le_iff_le ha ht).mp (hA ▸ p),(mg.le_iff_le hb ht).mp (hB ▸ q)⟩
    · rintro ⟨p,q⟩
      exact ⟨hA ▸ (mf.monotoneOn ha ht p),hB ▸ (mg.monotoneOn hb ht q)⟩

end EMClassification
#print axioms EMClassification.other_end_two_actual_monotone_vertical_constraints_exact_quadrant