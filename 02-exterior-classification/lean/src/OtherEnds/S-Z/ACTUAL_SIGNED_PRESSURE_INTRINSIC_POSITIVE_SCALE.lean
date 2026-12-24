import TOD6_OTHER_END_ACTUAL_WRITTEN_NORMALIZED_PAIRING
open scoped Matrix BigOperators
namespace EMClassification
noncomputable section

/-- Positive redefinition of the same cooriented boundary leaves its
written physical pressure unchanged, even before any estimate is taken. -/
theorem other_end_actual_signed_pressure_intrinsic_positive_scale
    (I : SpaceModel → Matrix Ix3 Ix3 ℝ) (f g : SpaceModel → ℝ)
    (U : SpaceModel → SpaceModel) (x : SpaceModel) (c : ℝ) (hc : 0 < c)
    (h : ∀ u : SpaceModel, fderiv ℝ g x u = c * fderiv ℝ f x u) :
    otherEndWrittenInwardPairing I f U x = otherEndWrittenInwardPairing I g U x := by
  let d := fun j : Ix3 => fderiv ℝ f x (endUnitAxis j)
  let q := ∑ i : Ix3, d i * ∑ j : Ix3, I x i j * d j
  have hInner (i : Ix3) :
      (∑ j : Ix3, I x i j * (c * d j)) = c * ∑ j : Ix3, I x i j * d j := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hOuter :
      (∑ i : Ix3, (c * d i) * ∑ j : Ix3, I x i j * (c * d j)) = c^2 * q := by
    dsimp only [q]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [hInner]
    ring
  have hSq : Real.sqrt (c^2*q) = c * Real.sqrt q := by
    rw [Real.sqrt_mul (sq_nonneg c),Real.sqrt_sq hc.le]
  unfold otherEndWrittenInwardPairing
  simp only [h]
  change fderiv ℝ f x (U x) / Real.sqrt q =
    (c * fderiv ℝ f x (U x)) /
      Real.sqrt (∑ i : Ix3, (c * d i) * ∑ j : Ix3, I x i j * (c * d j))
  rw [hOuter,hSq,mul_div_mul_left _ _ hc.ne']
end
end EMClassification
#print axioms EMClassification.other_end_actual_signed_pressure_intrinsic_positive_scale
