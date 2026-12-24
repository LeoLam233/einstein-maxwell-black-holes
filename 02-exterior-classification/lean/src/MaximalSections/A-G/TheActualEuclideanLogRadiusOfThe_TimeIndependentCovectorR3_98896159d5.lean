import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

namespace EMClassification.Tod4
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
set_option autoImplicit false

/-- The original Euclidean harmonic radius is not changed in the
outer matching annulus. Its logarithm in the stationary product
has a zero time derivative and radial covector of size at most
the reciprocal of its very same radius. -/
theorem c30rTod5_the_actual_cartesian_log_radius_has_its_constant_time_and_reciprocal_native_covector_bound
    {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (z : ℝ×E) (Z : z.2≠0) :
    ContDiffAt ℝ ∞ (fun x:ℝ×E=>Real.log ‖x.2‖) z ∧
    ‖fderiv ℝ (fun x:ℝ×E=>Real.log ‖x.2‖) z‖≤‖z.2‖⁻¹ ∧
    ∀ w:ℝ,fderiv ℝ (fun x:ℝ×E=>Real.log ‖x.2‖) z (w,0)=0 := by
  let snd : ℝ×E→L[ℝ]E := ContinuousLinearMap.snd ℝ ℝ E
  let ρ : ℝ×E→ℝ := fun x=>‖x.2‖
  have Zp : 0<ρ z := norm_pos_iff.mpr Z
  have c : ContDiffAt ℝ ∞ ρ z := (contDiffAt_norm ℝ Z).comp z contDiffAt_snd
  have h : HasFDerivAt ρ ((fderiv ℝ (norm : E→ℝ) z.2).comp snd) z :=
    ((contDiffAt_norm ℝ (n:=∞) Z).differentiableAt (by simp)).hasFDerivAt.comp z snd.hasFDerivAt
  have n : ‖fderiv ℝ ρ z‖≤1 := by
    apply norm_fderiv_le_of_lip' ℝ zero_le_one
    exact Eventually.of_forall (fun y=>by
      rw [one_mul,Real.norm_eq_abs]
      exact (abs_norm_sub_norm_le y.2 z.2).trans (le_max_right ‖y.1-z.1‖ ‖y.2-z.2‖))
  have d := (c.differentiableAt (by simp)).hasFDerivAt.log (ne_of_gt Zp)
  refine ⟨c.log (ne_of_gt Zp),?_,?_⟩
  · rw [d.fderiv]
    apply ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr Zp.le)
    intro v
    rw [ContinuousLinearMap.smul_apply,smul_eq_mul,Real.norm_eq_abs,abs_mul,
      abs_of_nonneg (inv_nonneg.mpr Zp.le),←Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (((fderiv ℝ ρ z).le_opNorm v).trans
      (by simpa only [one_mul] using mul_le_mul_of_nonneg_right n (norm_nonneg v)))
      (inv_nonneg.mpr Zp.le)
  · intro w
    rw [d.fderiv,h.fderiv]
    simp [snd]

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_actual_cartesian_log_radius_has_its_constant_time_and_reciprocal_native_covector_bound