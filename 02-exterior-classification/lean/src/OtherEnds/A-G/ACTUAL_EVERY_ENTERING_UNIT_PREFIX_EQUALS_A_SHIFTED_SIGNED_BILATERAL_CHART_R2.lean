import TOD6_OTHER_END_ACTUAL_A_TRUE_SMOOTH_UNIT_CLOCK_IS_LOCALLY_A_SIGNED_TRANSLATION
import TOD6_OTHER_END_ACTUAL_LOCAL_ACTUAL_ARCLENGTH_ROOMS_PREFIX_UNIQUENESS_R3
import TOD6_OTHER_END_ACTUAL_CUT_BILINEAR_UNIT_PRESSURE_PRICE_R3
open Set Filter Function Metric
open scoped Topology ContDiff
namespace EMClassification
noncomputable section

/-- A unit-speed prefix entering the central part of a genuine bilateral
chart has exactly one of its two orientations and agrees on an open germ.
This is enough to prolong that individual prefix without a global
orientation or a pre-existing global phase flow. -/
theorem other_end_actual_a_unit_curve_in_a_native_bilateral_clock_agrees_up_to_translation_and_sign
    (h : SpaceModel → SpaceModel →ₗ[ℝ] SpaceModel →ₗ[ℝ] ℝ)
    (c γ : ℝ → SpaceModel) (clock : SpaceModel → ℝ) (t : ℝ)
    (hc : ContDiffAt ℝ 1 c t) (hClk : ContDiffAt ℝ 1 clock (c t))
    (hγ : ContDiffAt ℝ 1 γ (clock (c t)))
    (hRead : ∀ᶠ s in 𝓝 t, γ (clock (c s))=c s)
    (hU : ∀ᶠ s in 𝓝 t, h (c s) (deriv c s) (deriv c s)=1)
    (hUγ : ∀ᶠ b in 𝓝 (clock (c t)), h (γ b) (deriv γ b) (deriv γ b)=1) :
    ∃ σ : ℝ, (σ=1 ∨ σ= -1) ∧
      ∀ᶠ s in 𝓝 t, clock (c s)=clock (c t)+σ*(s-t) ∧
        c s=γ (clock (c t)+σ*(s-t)) := by
  let q := clock ∘ c
  have hQ : ContDiffAt ℝ 1 q t := hClk.comp t hc
  have hNγ : ∀ᶠ s in 𝓝 t, ContDiffAt ℝ 1 γ (q s) :=
    hQ.continuousAt.tendsto.eventually (hγ.eventually (by decide))
  have hUs : ∀ᶠ s in 𝓝 t, h (γ (q s)) (deriv γ (q s)) (deriv γ (q s))=1 :=
    hQ.continuousAt.tendsto.eventually hUγ
  have hD : ∀ᶠ s in 𝓝 t, (deriv q s)^2=1 := by
    filter_upwards [hRead,eventually_eventually_nhds.mpr hRead,hUs,hU,hNγ,
      hQ.eventually (by decide)] with s he hLoc hA hB hS hq
    change γ (q s)=c s at he
    have hVγ : HasDerivAt (γ ∘ q) (deriv q s • deriv γ (q s)) s :=
      hS.differentiableAt_one.hasDerivAt.scomp s hq.differentiableAt_one.hasDerivAt
    have hEq : c =ᶠ[𝓝 s] γ ∘ q := hLoc.mono (fun y hy => hy.symm)
    have hVel : deriv c s = deriv q s • deriv γ (q s) := (hVγ.congr_of_eventuallyEq hEq).deriv
    rw [←he,hVel] at hB
    simp only [map_smul,LinearMap.smul_apply,smul_eq_mul,hA,mul_one] at hB
    simpa only [pow_two] using hB
  obtain ⟨σ,hσ,hLaw⟩ := other_end_actual_a_smooth_unit_clock_is_locally_signed_translation q t hQ hD
  refine ⟨σ,hσ,?_⟩
  filter_upwards [hLaw,hRead] with s hs hr
  exact ⟨hs,hr.symm.trans (congrArg γ hs)⟩

end
end EMClassification
#print axioms EMClassification.other_end_actual_a_unit_curve_in_a_native_bilateral_clock_agrees_up_to_translation_and_sign
