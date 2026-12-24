import TOD6_OTHER_END_ACTUAL_NORMALIZING_FACTOR_CONORMAL_DERIVATIVE_R2
import Mathlib.Analysis.Calculus.ContDiff.Deriv
open Set Filter Function
open scoped Topology ContDiff
namespace EMClassification
noncomputable section

/-- The first and second jets of the same signed cut along an actual
locally zero curve. This uses the original defining function, not a normal
field with independently prescribed derivative along that curve. -/
theorem other_end_actual_zero_curve_has_both_native_signed_constraint_jets
    (f : SpaceModel → ℝ) (c : ℝ → SpaceModel) (t : ℝ)
    (hf : ContDiffAt ℝ 2 f (c t)) (hc : ContDiffAt ℝ 2 c t)
    (hZero : ∀ᶠ s in 𝓝 t, f (c s)=0) :
    fderiv ℝ f (c t) (deriv c t)=0 ∧
    fderiv ℝ (fderiv ℝ f) (c t) (deriv c t) (deriv c t)
      + fderiv ℝ f (c t) (deriv (deriv c) t) = 0 := by
  have hG : ∀ᶠ s in 𝓝 t, fderiv ℝ f (c s) (deriv c s)=0 := by
    have hf₁ : ContDiffAt ℝ 1 f (c t) := hf.of_le (by norm_num)
    have hc₁ : ContDiffAt ℝ 1 c t := hc.of_le (by norm_num)
    filter_upwards [hc.continuousAt.tendsto.eventually (hf₁.eventually (by decide)),
      hc₁.eventually (by decide),eventually_eventually_nhds.mpr hZero] with s hs₁ hs₂ hs
    have hD : HasDerivAt (f ∘ c) (fderiv ℝ f (c s) (deriv c s)) s :=
      hs₁.differentiableAt_one.hasFDerivAt.comp_hasDerivAt s hs₂.differentiableAt_one.hasDerivAt
    have hO : HasDerivAt (f ∘ c) 0 s := (hasDerivAt_const s (0:ℝ)).congr_of_eventuallyEq hs
    exact hD.unique hO
  have hdf := ((hf.fderiv_right (m:=1) (by decide)).differentiableAt_one.hasFDerivAt).comp_hasDerivAt t
    ((hc.differentiableAt (by decide)).hasDerivAt)
  have hv := (hc.derivWithin (m:=1) (by decide)).differentiableAt_one.hasDerivAt
  have hD := hdf.clm_apply hv
  have hO : HasDerivAt (fun s => fderiv ℝ f (c s) (deriv c s)) 0 t :=
    (hasDerivAt_const t (0:ℝ)).congr_of_eventuallyEq hG
  exact ⟨hG.self_of_nhds,by simpa only [Function.comp_apply,add_comm] using hD.unique hO⟩

end
end EMClassification
#print axioms EMClassification.other_end_actual_zero_curve_has_both_native_signed_constraint_jets
