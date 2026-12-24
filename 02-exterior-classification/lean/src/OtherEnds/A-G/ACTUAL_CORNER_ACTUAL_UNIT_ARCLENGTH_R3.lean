import TOD6_OTHER_END_ACTUAL_CORNER_ARCLENGTH_PRIMITIVE_INVERSE_R3
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
open Set Filter Function
open scoped Topology ContDiff
namespace EMClassification
noncomputable section
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The arclength inverse reads back the same curve and gives exactly
one unit of speed in the actual induced bilinear metric at the
restart point. The normalization uses no alternative reference norm. -/
theorem other_end_actual_corner_same_metric_unit_arclength_at_restart
    (c : ℝ → X) (t : ℝ) (hc : ContDiffAt ℝ ∞ c t)
    (B : X →L[ℝ] X →L[ℝ] ℝ)
    (hn : 0 < B (fderiv ℝ c t 1) (fderiv ℝ c t 1))
    (F : ℝ → ℝ) (hF : ContDiffAt ℝ ∞ F t)
    (hd : HasDerivAt F (Real.sqrt (B (fderiv ℝ c t 1) (fderiv ℝ c t 1))) t) :
    ∃ b : ℝ → ℝ, b (F t) = t ∧ ContDiffAt ℝ ∞ b (F t) ∧
      (∀ᶠ s in 𝓝 (F t), F (b s) = s) ∧
      B (fderiv ℝ (c ∘ b) (F t) 1) (fderiv ℝ (c ∘ b) (F t) 1) = 1 := by
  let u := fderiv ℝ c t 1
  let v := Real.sqrt (B u u)
  have hv : 0 < v := Real.sqrt_pos.2 hn
  obtain ⟨b,hb,hbc,hInv,hRate⟩ :=
    other_end_actual_corner_arclength_primitive_has_true_inverse F t v hF hd hv
  have hcd : HasFDerivAt c (fderiv ℝ c t) (b (F t)) := by
    rw [hb]
    exact (hc.differentiableAt (by simp)).hasFDerivAt
  have hJet := (hcd.comp (F t) (hbc.differentiableAt (by simp)).hasFDerivAt).fderiv
  have hVelocity : fderiv ℝ (c ∘ b) (F t) 1 = v⁻¹ • u := by
    rw [hJet,ContinuousLinearMap.comp_apply,hRate]
    change fderiv ℝ c t (v⁻¹) = _
    calc
      fderiv ℝ c t (v⁻¹) = fderiv ℝ c t (v⁻¹ • (1:ℝ)) :=
        congrArg (fderiv ℝ c t) (mul_one _).symm
      _ = v⁻¹ • u := map_smul _ _ _
  refine ⟨b,hb,hbc,hInv,?_⟩
  simp only [hVelocity,map_smul,smul_apply,smul_eq_mul]
  have hV : v*v = B u u := Real.mul_self_sqrt hn.le
  rw [←hV]
  field_simp [hv.ne']

end
end EMClassification
#print axioms EMClassification.other_end_actual_corner_same_metric_unit_arclength_at_restart