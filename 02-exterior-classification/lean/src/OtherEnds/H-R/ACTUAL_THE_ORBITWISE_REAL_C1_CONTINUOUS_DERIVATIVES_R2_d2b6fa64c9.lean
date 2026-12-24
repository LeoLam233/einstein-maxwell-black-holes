import Mathlib.Analysis.Calculus.ContDiff.Deriv
import TOD6_HORIZON_GENERATOR_ACTUAL_AFFINE_CLOCK_R2
open Set Filter Function Metric
open scoped Topology ContDiff
namespace EMClassification
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 6500

theorem actual_original_C1_nonaffinity_makes_its_own_affine_factor_and_integrated_time_twice_continuously_differentiable
    (κ:ℝ→ℝ) (hκ:ContDiff ℝ 1 κ):ContDiff ℝ (1+1) (horizonGeneratorAffineFactor κ) ∧ ContDiff ℝ (1+1) (horizonGeneratorAffineClock κ):=by
  let P:=horizonGeneratorAffineFactor κ
  let Φ:=horizonGeneratorAffineClock κ
  have hp(s:ℝ):HasDerivAt P (κ s*P s) s:=horizon_generator_affine_factor_derivative κ hκ.continuous s
  have ht(s:ℝ):HasDerivAt Φ (P s) s:=horizon_generator_affine_clock_derivative κ hκ.continuous s
  have pC:Continuous P:=continuous_iff_continuousAt.mpr (fun s=>(hp s).continuousAt)
  have pD:deriv P=fun s=>κ s*P s:=funext fun s=>(hp s).deriv
  have tD:deriv Φ=P:=funext fun s=>(ht s).deriv
  have p1:ContDiff ℝ 1 P:=by
    change ContDiff ℝ (0+1) P
    apply contDiff_succ_iff_deriv.mpr
    refine ⟨fun s=>(hp s).differentiableAt,(by decide : (0:ℕ∞ω)≠ω).elim,?_⟩
    rw [pD]
    exact contDiff_zero.mpr (hκ.continuous.mul pC)
  constructor
  · change ContDiff ℝ (1+1) P
    apply contDiff_succ_iff_deriv.mpr
    refine ⟨fun s=>(hp s).differentiableAt,(by decide : (1:ℕ∞ω)≠ω).elim,?_⟩
    rw [pD]
    exact hκ.mul p1
  · change ContDiff ℝ (1+1) Φ
    apply contDiff_succ_iff_deriv.mpr
    exact ⟨fun s=>(ht s).differentiableAt,(by decide : (1:ℕ∞ω)≠ω).elim, tD.symm ▸ p1⟩
end
end EMClassification
#print axioms EMClassification.actual_original_C1_nonaffinity_makes_its_own_affine_factor_and_integrated_time_twice_continuously_differentiable
