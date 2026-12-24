import TOD6_OTHER_END_ACTUAL_TWO_ACTIVE_ROOTS_ONE_PROJECTION
open Set Filter Function
namespace EMClassification

/-- Two increasing actual side inequalities give the complete boundary
and open-side sign tests in the very same vertical strip. -/
theorem other_end_actual_two_active_axis_roots_read_whole_side
    (D F : ℝ → ℝ) (s t : ℝ) (I : Set ℝ)
    (hs : s ∈ I) (ht : t ∈ I) (hD : D s = 0) (hF : F t = 0)
    (hMD : StrictMonoOn D I) (hMF : StrictMonoOn F I) :
    ∀ z ∈ I, ((0 < D z ∧ 0 < F z) ↔ max s t < z) ∧
      ((0 ≤ D z ∧ 0 ≤ F z ∧ (D z = 0 ∨ F z = 0)) ↔ z = max s t) := by
  intro z hz
  have h1 : 0 < D z ↔ s < z := hD ▸ (hMD.lt_iff_lt hs hz)
  have h2 : 0 < F z ↔ t < z := hF ▸ (hMF.lt_iff_lt ht hz)
  have h3 : 0 ≤ D z ↔ s ≤ z := hD ▸ (hMD.le_iff_le hs hz)
  have h4 : 0 ≤ F z ↔ t ≤ z := hF ▸ (hMF.le_iff_le ht hz)
  have h5 : D z = 0 ↔ z = s := hD ▸ (hMD.injOn.eq_iff hz hs)
  have h6 : F z = 0 ↔ z = t := hF ▸ (hMF.injOn.eq_iff hz ht)
  refine ⟨by rw [h1,h2,max_lt_iff],?_⟩
  rw [h3,h4,h5,h6]
  constructor
  · rintro ⟨a,b,h | h⟩
    · rw [h] at b ⊢
      exact (max_eq_left b).symm
    · rw [h] at a ⊢
      exact (max_eq_right a).symm
  · rintro rfl
    exact ⟨le_max_left _ _,le_max_right _ _,
      (le_total t s).elim (fun h => Or.inl (max_eq_left h)) (fun h => Or.inr (max_eq_right h))⟩

end EMClassification
#print axioms EMClassification.other_end_actual_two_active_axis_roots_read_whole_side
