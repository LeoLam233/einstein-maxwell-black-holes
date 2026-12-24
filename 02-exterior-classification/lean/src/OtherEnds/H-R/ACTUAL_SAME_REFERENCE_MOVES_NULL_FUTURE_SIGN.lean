import TOD2_REALIZATION_ACTUAL_INTERPOLATED_NATIVE_OBSERVERS_SAME_FUTURE_R2

namespace EMClassification
noncomputable section
local notation "E" => SpaceTimeModel

/-- A fixed local Lorentz form, the original future observer, and the
two true future columns determine one common sign for every null line.
The two columns need not be orthogonal to the same spatial graph. -/
theorem other_end_actual_same_reference_moves_null_future_sign
    (B : E →L[ℝ] E →L[ℝ] ℝ) (A : E ≃L[ℝ] E)
    (R : ∀ u v, B u v = -(A u 0*A v 0)+∑ j : Ix3, A u j.succ*A v j.succ)
    (u n w k : E) (hu : B u u < 0) (hn : B n n < 0) (hw : B w w < 0)
    (hnu : B n u < 0) (hwu : B w u < 0)
    (hk : k ≠ 0) (hkk : B k k = 0) :
    B k w < 0 ↔ B k n < 0 := by
  have hN := (ConverseGlue.actual_lorentz_same_future_observers_can_be_interpolated
    B A R u n hu hn hnu 1 zero_le_one le_rfl).2 k hk hkk.le
  have hW := (ConverseGlue.actual_lorentz_same_future_observers_can_be_interpolated
    B A R u w hu hw hwu 1 zero_le_one le_rfl).2 k hk hkk.le
  change B k ((1-(1:ℝ)) • u+(1:ℝ) • n) < 0 ↔ B k u < 0 at hN
  change B k ((1-(1:ℝ)) • u+(1:ℝ) • w) < 0 ↔ B k u < 0 at hW
  simp only [sub_self,zero_smul,one_smul,zero_add] at hN hW
  exact hW.trans hN.symm

end
end EMClassification
#print axioms EMClassification.other_end_actual_same_reference_moves_null_future_sign