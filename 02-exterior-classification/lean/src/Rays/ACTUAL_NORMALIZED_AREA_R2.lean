import RAY_ACTUAL_GRAM_AREA_MONOTONE

open Set
namespace EMClassification

/-- Normalize the same induced Gram area by its positive sphere
value. This is the original density relative to dA(y), not a new
reference Euclidean measure for the physical sphere. -/
noncomputable def normalizedRayArea (D : ℝ → ℝ) (t : ℝ) :=
  Real.sqrt (D t) / Real.sqrt (D 0)

theorem normalizedRayArea_start {D : ℝ → ℝ} (h₀ : 0 < D 0) :
    normalizedRayArea D 0 = 1 :=
  div_self (Real.sqrt_pos.mpr h₀).ne'

theorem normalizedRayArea_antitone {b : ℝ} {D D' : ℝ → ℝ}
    (hc : ContinuousOn D (Icc 0 b))
    (hd : ∀ t ∈ Ioo 0 b, HasDerivAt D (D' t) t)
    (hn : ∀ t ∈ Icc 0 b, 0 ≤ D t)
    (hs : ∀ t ∈ Ioo 0 b, 0 < D t → D' t ≤ 0) :
    AntitoneOn (normalizedRayArea D) (Icc 0 b) := by
  intro x hx y hy hxy
  exact div_le_div_of_nonneg_right (rayGramArea_antitone hc hd hn hs hx hy hxy) (Real.sqrt_nonneg _)

theorem normalizedRayArea_bounds {b : ℝ} {D D' : ℝ → ℝ}
    (h₀ : 0 < D 0)
    (hc : ContinuousOn D (Icc 0 b))
    (hd : ∀ t ∈ Ioo 0 b, HasDerivAt D (D' t) t)
    (hn : ∀ t ∈ Icc 0 b, 0 ≤ D t)
    (hs : ∀ t ∈ Ioo 0 b, 0 < D t → D' t ≤ 0)
    {t : ℝ} (ht : t ∈ Icc 0 b) :
    0 ≤ normalizedRayArea D t ∧ normalizedRayArea D t ≤ 1 := by
  refine ⟨div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _),?_⟩
  rw [← normalizedRayArea_start h₀]
  exact normalizedRayArea_antitone hc hd hn hs ⟨le_rfl,ht.1.trans ht.2⟩ ht ht.1

end EMClassification

#print axioms EMClassification.normalizedRayArea_start
#print axioms EMClassification.normalizedRayArea_antitone
#print axioms EMClassification.normalizedRayArea_bounds
