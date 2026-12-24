import CLASSIFICATION_TARGET_G_R2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic

/-! The exact signed charge pair in the published converse is read
from one electric solution and one constant duality rotation. The
zero-charge case is included without dividing by its norm. -/
namespace EMClassification.KNParameters
noncomputable section
set_option autoImplicit false

theorem kn_actual_original_dyonic_single_angle (qe qm:ℝ) :
    ∃ θ:ℝ,qe=Real.sqrt (qe^2+qm^2)*Real.cos θ ∧
      qm=Real.sqrt (qe^2+qm^2)*Real.sin θ := by
  let q := Real.sqrt (qe^2+qm^2)
  have q0 : 0≤q := Real.sqrt_nonneg _
  have q₂ : q^2=qe^2+qm^2 := Real.sq_sqrt (by positivity)
  by_cases h:q=0
  · have e : qe=0 := by nlinarith only [q₂,h,sq_nonneg qm]
    have m : qm=0 := by nlinarith only [q₂,h,sq_nonneg qe]
    change ∃ θ:ℝ,qe=q*Real.cos θ ∧ qm=q*Real.sin θ
    exact ⟨0,by simp [e,h],by simp [m,h]⟩
  have qp : 0<q := lt_of_le_of_ne q0 (Ne.symm h)
  have Q : |qe|≤q := by
    apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ)≠0) q0
    rw [sq_abs,q₂]
    exact le_add_of_nonneg_right (sq_nonneg qm)
  let a := Real.arccos (qe/q)
  have A : Real.cos a=qe/q := Real.cos_arccos
      (by rw [le_div_iff₀ qp,neg_one_mul];exact ((abs_le.mp Q).1))
      ((div_le_iff₀ qp).2 (by simpa only [one_mul] using (abs_le.mp Q).2))
  have S : 0≤Real.sin a := Real.sin_nonneg_of_nonneg_of_le_pi
    (Real.arccos_nonneg _) (Real.arccos_le_pi _)
  have E : q*Real.cos a=qe := by rw [A];field_simp
  have P : (q*Real.sin a)^2=qm^2 := by
    have r := congrArg (fun x:ℝ=>q^2*x) (Real.sin_sq_add_cos_sq a)
    have er := congrArg (fun x:ℝ=>x^2) E
    simp only [mul_pow, mul_add, mul_one] at r er ⊢
    linarith only [r,er,q₂]
  have em : q*Real.sin a=|qm| := by
    have R := mul_nonneg q0 S
    apply le_antisymm
    · apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ)≠0) (abs_nonneg qm)
      rw [sq_abs,P]
    · apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ)≠0) R
      rw [sq_abs,P]
  by_cases hm:0≤qm
  · exact ⟨a,E.symm,by rw [em,abs_of_nonneg hm]⟩
  · refine ⟨-a,by rw [Real.cos_neg];exact E.symm,?_⟩
    rw [Real.sin_neg,mul_neg,em,abs_of_neg (lt_of_not_ge hm),neg_neg]

end
end EMClassification.KNParameters
#print axioms EMClassification.KNParameters.kn_actual_original_dyonic_single_angle
