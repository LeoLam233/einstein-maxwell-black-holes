import TOD6_OTHER_END_ACTUAL_SAME_RAISED_CONORMAL_UNIT_METRIC_R3
open Set Filter Matrix
open scoped Topology Matrix BigOperators
namespace EMClassification
noncomputable section

/-- Positive rescaling of a true sheet row changes neither its normalized
raised vector nor its orientation, including in swapped two-sheet charts. -/
theorem other_end_actual_normalized_raised_native_conormal_invariant_on_positive_row
    (I : SpaceModel → Matrix Ix3 Ix3 ℝ) (f a : SpaceModel → ℝ)
    (x : SpaceModel) (c : ℝ) (hc : 0 < c)
    (hD : ∀ v, fderiv ℝ a x v = c * fderiv ℝ f x v) :
    otherEndWrittenUnitConormal I a x = otherEndWrittenUnitConormal I f x := by
  have hQ : otherEndWrittenRaisedConormal I a x = c • otherEndWrittenRaisedConormal I f x := by
    ext i
    change (∑ j, I x i j * fderiv ℝ a x (endUnitAxis j)) =
      c * (∑ j, I x i j * fderiv ℝ f x (endUnitAxis j))
    simp_rw [hD]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hL : otherEndWrittenConormalLength I a x = c * otherEndWrittenConormalLength I f x := by
    unfold otherEndWrittenConormalLength
    rw [hD,hQ,map_smul,smul_eq_mul,←mul_assoc,←sq,Real.sqrt_mul (sq_nonneg c),
      Real.sqrt_sq_eq_abs,abs_of_pos hc]
  rw [otherEndWrittenUnitConormal,otherEndWrittenUnitConormal,hL,hQ,smul_smul]
  rw [_root_.mul_inv_rev,mul_assoc,inv_mul_cancel₀ hc.ne',mul_one]

end
end EMClassification
#print axioms EMClassification.other_end_actual_normalized_raised_native_conormal_invariant_on_positive_row
