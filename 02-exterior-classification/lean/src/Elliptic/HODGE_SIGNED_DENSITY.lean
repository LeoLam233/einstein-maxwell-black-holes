import NULL_AREA_VOLUME_PULLBACK

/-! The physical spacetime orientation, not the choice of sign of a
time coordinate, supplies the sign missing from the unsigned density rule. -/
namespace EMClassification.Tod4
noncomputable section

theorem orientation_signed_abs_four
    (a b j : ℝ) (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1)
    (hpos : 0 < a * b * j) : a * |j| = b * j := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · simp at hpos
    simp [abs_of_pos hpos]
  · have hj : j < 0 := by linarith
    simp [abs_of_neg hj]
  · have hj : j < 0 := by linarith
    simp [abs_of_neg hj]
  · have hj : 0 < j := by linarith
    simp [abs_of_pos hj]

theorem signedLorentzVolume_pullback
    {ι : Type*} [Fintype ι] [DecidableEq ι] (g g' J : Matrix ι ι ℝ)
    (a b : ℝ) (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1)
    (hg : g.det < 0) (hg' : g'.det < 0)
    (hmet : g' = J.transpose*g*J) (hpos : 0 < a*b*J.det) :
    a * Real.sqrt (-g'.det) = (b * Real.sqrt (-g.det)) * J.det := by
  have hρ : Real.sqrt (-g'.det) = |J.det| * Real.sqrt (-g.det) := by
    rw [← abs_of_neg hg', ← abs_of_neg hg, hmet]
    exact chartVolume_pullback g J
  calc
    _ = (a * |J.det|) * Real.sqrt (-g.det) := by rw [hρ]; ring
    _ = _ := by rw [orientation_signed_abs_four a b _ ha hb hpos]; ring

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.orientation_signed_abs_four
#print axioms EMClassification.Tod4.signedLorentzVolume_pullback