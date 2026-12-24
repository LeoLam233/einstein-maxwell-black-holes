import NULL_AREA_AC_TRUNCATED_R2
import Mathlib.Analysis.Calculus.Deriv.Slope

open Set Filter MeasureTheory
namespace EMClassification

/-- The finite original ray inequality uses only monotonicity of the
area on the actual closed ray interval and AC there. Even when the
cutoff value of the test is nonzero it retains the endpoint term. -/
theorem nullArea_truncated_of_antitone {r : ℝ} (hr : 0 ≤ r) (A φ : ℝ → ℝ)
    (hA : AbsolutelyContinuousOnInterval A 0 r)
    (hφ : AbsolutelyContinuousOnInterval φ 0 r)
    (hAnt : AntitoneOn A (Icc 0 r))
    (initial : φ 0 = 0) (hA₀ : A 0 = 1) (ar : 0 ≤ A r)
    (bounds : ∀ t ∈ Icc 0 r, 0 ≤ φ t ∧ φ t ≤ 1) :
    (∫ t in (0:ℝ)..r, A t * deriv φ t) ∈ Icc (0:ℝ) 1 := by
  rcases hr.eq_or_lt with hr | hr
  · rw [← hr,intervalIntegral.integral_same]
    exact ⟨le_rfl,zero_le_one⟩
  have hsign (t : ℝ) (ht : t ∈ Icc 0 r) : deriv A t ≤ 0 := by
    by_cases hd : DifferentiableAt ℝ A t
    · rw [← hd.derivWithin (uniqueDiffOn_Icc hr t ht)]
      exact hAnt.derivWithin_nonpos
    · rw [deriv_zero_of_not_differentiableAt hd]
  have h := AreaRecurrence.truncated_ac_area_variation hr.le A φ hA hφ
    hA.intervalIntegrable_deriv (hA.intervalIntegrable_deriv.mul_continuousOn hφ.continuousOn)
    initial ar bounds hsign
  exact ⟨h.1,h.2.trans_eq hA₀⟩

end EMClassification
#print axioms EMClassification.nullArea_truncated_of_antitone
