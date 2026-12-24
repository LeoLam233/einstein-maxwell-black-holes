import integration_tod3.RestActualMassChargeNormalization
import integration_tod3.RecoveryActualPrescribedTrueProductRotation

/-! The phase in the pointwise inverse and the one which normalized the
true ADM-end flux are identical. The returned charges have their original
signs; zero or pure magnetic charges do not need a separate convention. -/
namespace EMClassification.Tod3.Recovery
open Set Filter Function Tod4 RestHarmonic
open scoped Topology ContDiff Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3100000

theorem kn_actual_every_original_unit_charge_phase_is_a_single_real_angle_with_its_exact_two_signs
    (q:ℂ) (one:Complex.normSq q=1):
    ∃γ:ℝ,Real.cos γ=q.re ∧ Real.sin γ=q.im := by
  have sq:q.re^2+q.im^2=1:=by rw [Complex.normSq_apply] at one;nlinarith only [one]
  have R:q.re∈Icc (-1:ℝ) 1:=by constructor <;> nlinarith only [sq,sq_nonneg q.im,sq_nonneg (q.re-1),sq_nonneg (q.re+1)]
  have cs:=Real.cos_arccos R.1 R.2
  have sn:Real.sin (Real.arccos q.re)=|q.im|:=by
    rw [Real.sin_arccos,show 1-q.re^2=q.im^2 by linarith only [sq],Real.sqrt_sq_eq_abs]
  by_cases h:0≤q.im
  · exact ⟨Real.arccos q.re,cs,sn.trans (abs_of_nonneg h)⟩
  · refine ⟨-(Real.arccos q.re),?_,?_⟩
    · rwa [Real.cos_neg]
    · rw [Real.sin_neg,sn,abs_of_neg (lt_of_not_ge h),neg_neg]

theorem kn_actual_one_original_mass_unit_charge_phase_normalizes_the_end_and_recovers_electric_AND_magnetic_flux_with_the_same_orientation
    (m e b:ℝ) (mp:0<m):
    let Z:=((e:ℂ)-Complex.I*(b:ℂ))/(m:ℂ)
    let q:=restActualChargeNormalizingPhase Z
    let β:=Real.sqrt (Complex.normSq Z)
    ∃γ:ℝ,Real.cos γ=q.re ∧ Real.sin γ=q.im ∧ q*Z=(β:ℂ) ∧ e=m*β*Real.cos γ ∧ b=m*β*Real.sin γ := by
  intro Z q β
  obtain ⟨unit,h⟩:=rest_mass_actual_single_phase_normalizes_signed_charge Z
  change Complex.normSq q=1 at unit
  change q*Z=(β:ℂ) at h
  obtain ⟨γ,cos_,sin_⟩:=kn_actual_every_original_unit_charge_phase_is_a_single_real_angle_with_its_exact_two_signs q unit
  have em:q*((e:ℂ)-Complex.I*(b:ℂ))=(β:ℂ)*(m:ℂ):=by
    change q*(((e:ℂ)-Complex.I*(b:ℂ))/(m:ℂ))=(β:ℂ) at h
    rw [←mul_div_assoc] at h
    exact (div_eq_iff (by exact_mod_cast mp.ne' : (m:ℂ)≠0)).mp h
  have rr:=congrArg Complex.re em
  have ii:=congrArg Complex.im em
  simp [Complex.mul_re,Complex.mul_im] at rr ii
  have qsq:q.re^2+q.im^2=1:=by rw [Complex.normSq_apply] at unit;nlinarith only [unit]
  refine ⟨γ,cos_,sin_,h,?_,?_⟩
  · rw [cos_]
    calc e=e*(q.re^2+q.im^2):=by rw [qsq,mul_one]
         _=m*β*q.re:=by linear_combination q.re*rr+q.im*ii
  · rw [sin_]
    calc b=b*(q.re^2+q.im^2):=by rw [qsq,mul_one]
         _=m*β*q.im:=by linear_combination q.im*rr-q.re*ii

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_one_original_mass_unit_charge_phase_normalizes_the_end_and_recovers_electric_AND_magnetic_flux_with_the_same_orientation
