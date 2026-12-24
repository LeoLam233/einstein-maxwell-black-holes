import TOD6_OTHER_END_ACTUAL_PRESSURE_TWO_SIGNS_VANISH
import TOD6_OTHER_END_ACTUAL_WRITTEN_PAIRING_C1_SAME_CONTINUED_SHEET
open Set Filter Function
open scoped Topology
namespace EMClassification
noncomputable section

/-- Reversing the same physical pressure test preserves both regularity
and the sharp tangent derivative price; no second geometric room or
normal derivative estimate is needed. -/
theorem other_end_actual_reversed_test_pressure_keeps_same_tangent_price
    (I : SpaceModel → Matrix Ix3 Ix3 ℝ) (f : SpaceModel → ℝ) (U : SpaceModel → SpaceModel)
    (x : SpaceModel) (C : ℝ)
    (hP : ContDiffAt ℝ 1 (otherEndWrittenInwardPairing I f U) x)
    (hD : ∀ w, fderiv ℝ f x w = 0 →
      |fderiv ℝ (otherEndWrittenInwardPairing I f U) x w| ≤ C*‖w‖) :
    let V := fun y => -U y
    ContDiffAt ℝ 1 (otherEndWrittenInwardPairing I f V) x ∧
      ∀ w, fderiv ℝ f x w = 0 →
        |fderiv ℝ (otherEndWrittenInwardPairing I f V) x w| ≤ C*‖w‖ := by
  intro V
  have he : otherEndWrittenInwardPairing I f V = -(otherEndWrittenInwardPairing I f U) :=
    funext (fun y => other_end_actual_written_pairing_negates_same_test_field I f U y)
  rw [he]
  refine ⟨hP.neg,?_⟩
  have h := (hP.differentiableAt (by simp)).hasFDerivAt.neg.fderiv
  intro w hw
  rw [h,_root_.neg_apply,abs_neg]
  exact hD w hw

end
end EMClassification
#print axioms EMClassification.other_end_actual_reversed_test_pressure_keeps_same_tangent_price
