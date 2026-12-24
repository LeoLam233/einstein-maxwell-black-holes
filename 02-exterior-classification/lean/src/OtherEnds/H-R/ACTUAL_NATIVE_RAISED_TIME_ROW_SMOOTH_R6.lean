import TOD2_NORM_ACTUAL_HODGE_PHASE_COEFFICIENTS_R5
import TOD6_OTHER_END_ACTUAL_NATIVE_RAISE_TIME_ROW_SPATIAL
open Set Filter Function Matrix EMClassification.Tod4
open scoped BigOperators ContDiff
namespace EMClassification
noncomputable section
abbrev OtherEndNativeArray := Ix4 → Ix4 → ℝ

/-- One fixed algebraic observable of the native original metric and
Killing form. It raises the time row of the form or its physical
dual; only the native spatial slots are retained. -/
def otherEndNativeRaisedTimeRow
    (s : ℝ) (dual : Bool) (i : Ix3) (q : OtherEndNativeArray × OtherEndNativeArray) : ℝ :=
  ∑ j : Ix3, ((Matrix.of q.1 : FourMatrix)⁻¹) i.succ j.succ *
    (if dual then physicalPointDual (Matrix.of q.1) (Matrix.of q.2) s 0 j.succ else q.2 0 j.succ)

theorem other_end_actual_native_raised_time_row_smooth_on_lorentz_matrices
    (s : ℝ) (dual : Bool) (i : Ix3) :
    ContDiffOn ℝ ∞ (otherEndNativeRaisedTimeRow s dual i)
      {q : OtherEndNativeArray × OtherEndNativeArray | (Matrix.of q.1 : FourMatrix).det < 0} := by
  let S : Set (OtherEndNativeArray × OtherEndNativeArray) := {q | (Matrix.of q.1 : FourMatrix).det < 0}
  have hG (i j : Ix4) : ContDiffOn ℝ ∞ (fun q : OtherEndNativeArray × OtherEndNativeArray => q.1 i j) S :=
    ((ContinuousLinearMap.proj j : (Ix4 → ℝ) →L[ℝ] ℝ).contDiff.comp
      ((ContinuousLinearMap.proj i : OtherEndNativeArray →L[ℝ] (Ix4 → ℝ)).contDiff.comp contDiff_fst)).contDiffOn
  have hF (i j : Ix4) : ContDiffOn ℝ ∞ (fun q : OtherEndNativeArray × OtherEndNativeArray => q.2 i j) S :=
    ((ContinuousLinearMap.proj j : (Ix4 → ℝ) →L[ℝ] ℝ).contDiff.comp
      ((ContinuousLinearMap.proj i : OtherEndNativeArray →L[ℝ] (Ix4 → ℝ)).contDiff.comp contDiff_snd)).contDiffOn
  have hI (i j : Ix4) : ContDiffOn ℝ ∞ (fun q : OtherEndNativeArray × OtherEndNativeArray => ((Matrix.of q.1 : FourMatrix)⁻¹) i j) S :=
    actualMatrix_inverse_coefficient_contDiffOn S (fun q => Matrix.of q.1) hG (fun q hq => (show (Matrix.of q.1 : FourMatrix).det < 0 from hq).ne) i j
  have hDual (i j : Ix4) : ContDiffOn ℝ ∞ (fun q : OtherEndNativeArray × OtherEndNativeArray => physicalPointDual (Matrix.of q.1) (Matrix.of q.2) s i j) S := by
    have hEq (q : OtherEndNativeArray × OtherEndNativeArray) : physicalPointDual (Matrix.of q.1) (Matrix.of q.2) s i j = s * physicalPointDual (Matrix.of q.1) (Matrix.of q.2) 1 i j := by
      unfold physicalPointDual signedHodgeMatrix
      ring
    simp_rw [hEq,norm_actual_hodge_same_input_two_form_linear_coefficients]
    apply contDiffOn_const.mul
    apply norm_actual_contDiffOn_finite_sum
    intro a _
    apply norm_actual_contDiffOn_finite_sum
    intro b _
    exact (norm_actual_hodge_coefficient_smooth_on_negative_determinant S (fun q => Matrix.of q.1) hG (fun _ h => h) i j a b).mul (hF a b)
  unfold otherEndNativeRaisedTimeRow
  apply norm_actual_contDiffOn_finite_sum
  intro j _
  cases dual
  · exact (hI i.succ j.succ).mul (hF 0 j.succ)
  · exact (hI i.succ j.succ).mul (hDual 0 j.succ)

end
end EMClassification
#print axioms EMClassification.other_end_actual_native_raised_time_row_smooth_on_lorentz_matrices