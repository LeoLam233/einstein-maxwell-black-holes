import TOD6_HORIZON_GENERATOR_ACTUAL_AFFINE_CLOCK_R2
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Order.IntermediateValue

open Set Filter Function
open scoped Topology
namespace EMClassification

theorem horizon_generator_affine_clock_strict_mono
    (κ : ℝ → ℝ) (hκ : Continuous κ) :
    StrictMono (horizonGeneratorAffineClock κ) := by
  intro a b hab
  let Φ := horizonGeneratorAffineClock κ
  let P := horizonGeneratorAffineFactor κ
  have hd (s : ℝ) : HasDerivAt Φ (P s) s := horizon_generator_affine_clock_derivative κ hκ s
  have hC : Continuous Φ := continuous_iff_continuousAt.mpr (fun s => (hd s).continuousAt)
  obtain ⟨s,_,hS⟩ := exists_hasDerivAt_eq_slope Φ P hab hC.continuousOn (fun t _ => hd t)
  have he := (eq_div_iff (sub_pos.mpr hab).ne').mp hS
  have hp : 0 < P s := horizon_generator_affine_factor_positive κ s
  have hpos := mul_pos hp (sub_pos.mpr hab)
  change Φ a < Φ b
  linarith only [hpos,he]

theorem horizon_generator_affine_clock_hit_before_bound
    (κ : ℝ → ℝ) (hκ : Continuous κ) (s₁ u : ℝ) (hs : 0 ≤ s₁)
    (hu : 0 ≤ u) (hU : u ≤ horizonGeneratorAffineClock κ s₁) :
    ∃! s : ℝ, s ∈ Icc 0 s₁ ∧ horizonGeneratorAffineClock κ s = u := by
  let Φ := horizonGeneratorAffineClock κ
  have h0 : Φ 0 = 0 := by simp [Φ,horizonGeneratorAffineClock]
  have hC : Continuous Φ := continuous_iff_continuousAt.mpr (fun s =>
    (horizon_generator_affine_clock_derivative κ hκ s).continuousAt)
  have hMem : u ∈ Icc (Φ 0) (Φ s₁) := ⟨by rwa [h0],hU⟩
  obtain ⟨s,hs',he⟩ := intermediate_value_Icc hs hC.continuousOn hMem
  exact ⟨s,⟨hs',he⟩,fun t ht => (horizon_generator_affine_clock_strict_mono κ hκ).injective
    (ht.2.trans he.symm)⟩

end EMClassification
#print axioms EMClassification.horizon_generator_affine_clock_strict_mono
#print axioms EMClassification.horizon_generator_affine_clock_hit_before_bound