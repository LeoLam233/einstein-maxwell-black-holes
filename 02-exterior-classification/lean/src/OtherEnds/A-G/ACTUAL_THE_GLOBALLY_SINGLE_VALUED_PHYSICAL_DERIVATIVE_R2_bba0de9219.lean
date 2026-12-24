import TOD6_OTHER_END_ACTUAL_THE_ORBITWISE_REAL_C1_NONAFFINITY_GIVES_THE_ORIGINAL_EXPONENTIAL_AFFINE_FACTOR_AND_THE_ORIGINAL_INTEGRATED_CLOCK_TWO_TRUE_CONTINUOUS_DERIVATIVES_R2
import TOD6_HORIZON_GENERATOR_AFFINE_CLOCK_INVERSE_RANGE
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
open Set Filter Function
open scoped Topology ContDiff
namespace EMClassification
noncomputable section
theorem actual_global_inverse_of_the_true_affine_clock_is_local_C2_with_the_reciprocal_real_orbit_derivative
    (κ:ℝ→ℝ) (hκ:ContDiff ℝ 1 κ):
    let Φ:=horizonGeneratorAffineClock κ
    let P:=horizonGeneratorAffineFactor κ
    let ψ:=Function.invFun Φ
    (∀ s:ℝ,ψ (Φ s)=s) ∧ ∀ s:ℝ,ContDiffAt ℝ (1+1) ψ (Φ s) ∧
      (∀ᶠ t in 𝓝 (Φ s),Φ (ψ t)=t) ∧ HasDerivAt ψ (P s)⁻¹ (Φ s):=by
  classical
  let Φ:=horizonGeneratorAffineClock κ
  let P:=horizonGeneratorAffineFactor κ
  let ψ:=Function.invFun Φ
  have li:Function.LeftInverse ψ Φ:=Function.leftInverse_invFun (horizon_generator_affine_clock_strict_mono κ hκ.continuous).injective
  refine ⟨li,?_⟩
  intro s
  have hp:P s≠0:=(horizon_generator_affine_factor_positive κ s).ne'
  have hd:HasDerivAt Φ (P s) s:=horizon_generator_affine_clock_derivative κ hκ.continuous s
  have hc:ContDiffAt ℝ (1+1) Φ s:=(actual_original_C1_nonaffinity_makes_its_own_affine_factor_and_integrated_time_twice_continuously_differentiable κ hκ).2.contDiffAt
  let L:ℝ→L[ℝ]ℝ:=P s • ContinuousLinearMap.id ℝ ℝ
  let J:ℝ→L[ℝ]ℝ:=(P s)⁻¹ • ContinuousLinearMap.id ℝ ℝ
  let D:ℝ≃L[ℝ]ℝ:=ContinuousLinearEquiv.equivOfInverse L J
    (fun x=>by change (P s)⁻¹*(P s*x)=x;field_simp) (fun x=>by change P s*((P s)⁻¹*x)=x;field_simp)
  have heD:D.toContinuousLinearMap=ContinuousLinearMap.toSpanSingleton ℝ (P s):=by
    apply ContinuousLinearMap.ext
    intro t
    change P s*t=t*P s
    exact mul_comm _ _
  have hD:HasFDerivAt Φ D.toContinuousLinearMap s:=heD.symm ▸ hd.hasFDerivAt
  let e:=hc.toOpenPartialHomeomorph Φ hD (by decide)
  have ht:Φ s∈e.target:=hc.image_mem_toOpenPartialHomeomorph_target hD (by decide)
  have read:∀ᶠ t in 𝓝 (Φ s),ψ t=e.symm t ∧ Φ (ψ t)=t:=by
    filter_upwards [e.open_target.mem_nhds ht] with t ht'
    have hright:Φ (e.symm t)=t:=e.right_inv ht'
    have hψ:ψ t=e.symm t:=((congrArg ψ hright).symm.trans (li _))
    exact ⟨hψ,hψ ▸ hright⟩
  have home:ContDiffAt ℝ (1+1) e.symm (Φ s):=hc.to_localInverse hD (by decide)
  have hψ:ContDiffAt ℝ (1+1) ψ (Φ s):=home.congr_of_eventuallyEq (read.mono fun _ h=>h.1)
  have hdψ:HasDerivAt ψ (deriv ψ (Φ s)) (Φ s):=(hψ.differentiableAt (by norm_num)).hasDerivAt
  have hsψ:HasDerivAt Φ (P s) (ψ (Φ s)):=(li s).symm ▸ hd
  have hder:HasDerivAt (fun t:ℝ=>t) (P s*deriv ψ (Φ s)) (Φ s):=(hsψ.comp (Φ s) hdψ).congr_of_eventuallyEq (read.mono fun _ h=>h.2.symm)
  have prodEq:P s*deriv ψ (Φ s)=1:=hder.unique (hasDerivAt_id _)
  refine ⟨hψ,read.mono (fun _ h=>h.2),hdψ.congr_deriv ?_⟩
  change deriv ψ (Φ s)=(P s)⁻¹
  calc deriv ψ (Φ s)=1/P s := (eq_div_iff hp).mpr ((mul_comm _ _).trans prodEq)
       _=(P s)⁻¹ := one_div _
end
end EMClassification
#print axioms EMClassification.actual_global_inverse_of_the_true_affine_clock_is_local_C2_with_the_reciprocal_real_orbit_derivative
