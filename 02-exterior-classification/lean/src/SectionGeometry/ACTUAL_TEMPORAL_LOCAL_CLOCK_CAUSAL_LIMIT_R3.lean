import TOD4_S1_ACTUAL_CAUSAL_CURVE_STRICT_CONORMAL_CROSSING
import TOD4_S1_ACTUAL_TEMPORAL_STRICT_DUAL_DETECTS_CAUSAL_R2
import Mathlib.Analysis.Calculus.Deriv.Slope

open Set Filter Function MeasureTheory
open scoped Topology
namespace EMClassification.Tod4
noncomputable section

/-- Passage to the local causal limit uses only values of the
original path, not convergence of its derivatives. Strict
coordinate pace therefore survives after taking the diagonal
subsequence and excludes collapse to a constant arc. -/
theorem actualS1_actual_causal_limit_preserves_clock_chord
    (γ : ℕ→ℝ→SpaceTimeModel) (b : ℝ→SpaceTimeModel)
    (ℓ : SpaceTimeModel→L[ℝ]ℝ) (c : ℝ) (s t : ℝ)
    (S : Tendsto (fun n=>γ n s) atTop (𝓝 (b s)))
    (T : Tendsto (fun n=>γ n t) atTop (𝓝 (b t)))
    (C : ∀ᶠ n in atTop,c*(t-s)≤ℓ (γ n t-γ n s)) :
    c*(t-s)≤ℓ (b t-b s) :=
  ge_of_tendsto (ℓ.continuous.continuousAt.tendsto.comp (T.sub S)) C

theorem actualS1_actual_limit_clock_positive_derivative
    (b : ℝ→SpaceTimeModel) (ℓ : SpaceTimeModel→L[ℝ]ℝ) (t c : ℝ)
    (D : DifferentiableAt ℝ b t)
    (C : ∀ᶠ s in 𝓝[>] t,c*(s-t)≤ℓ (b s-b t)) :
    c≤ℓ (deriv b t) := by
  let f := fun s=>ℓ (b s)
  have ED : HasDerivAt f (ℓ (deriv b t)) t := ℓ.hasFDerivAt.comp_hasDerivAt t D.hasDerivAt
  have L : Tendsto (slope f t) (𝓝[>] t) (𝓝 (ℓ (deriv b t))) :=
    ED.tendsto_slope.mono_left (nhdsWithin_mono _ (fun _ h=>ne_of_gt h))
  have pace : ∀ᶠ s in 𝓝[>] t,c≤slope f t s := by
    have M : ∀ᶠ s in 𝓝[>] t,t<s := self_mem_nhdsWithin
    filter_upwards [C,M] with s S T
    rw [slope_def_field]
    apply (le_div_iff₀ (sub_pos.mpr T)).mpr
    simpa only [f,map_sub] using S
  exact ge_of_tendsto L pace

/-- Combining one positive reference pace with the tests by all
strict future timelike covectors gives the actual original
future cone of the limit, at every differentiability point. -/
theorem actualS1_actual_limit_derivative_in_original_future_cone
    {G : Cov2} {O : Set SpaceTimeModel} {V : SpaceTimeModel→SpaceTimeModel}
    (L : ChartCone G O V) (b : ℝ→SpaceTimeModel) (t : ℝ) (B : b t∈O)
    (D : DifferentiableAt ℝ b t)
    (c : ℝ) (c0 : 0<c) (ℓ : SpaceTimeModel→L[ℝ]ℝ)
    (pace : ∀ᶠ s in 𝓝[>] t,c*(s-t)≤ℓ (b s-b t))
    (all : ∀ w,ChartTimelike G V (b t) w→ ∀ᶠ s in 𝓝[>] t,
      0≤ -(chartB G (b t)) (b s-b t) w) :
    ChartCausal G V (b t) (deriv b t) := by
  have H := actualS1_actual_limit_clock_positive_derivative b ℓ t c D pace
  have N : deriv b t≠0 := by
    intro N
    rw [N,map_zero] at H
    exact c0.not_ge H
  apply actualS1_original_closed_future_cone_reads_every_strict_dual L (b t) B _ N
  intro w W
  let q := -((chartB G (b t)).flip w)
  have H' : ∀ᶠ s in 𝓝[>] t,(0:ℝ)*(s-t)≤q (b s-b t) := by
    filter_upwards [all w W] with s S
    simpa only [zero_mul,q,neg_apply,ContinuousLinearMap.flip_apply] using S
  have HH := actualS1_actual_limit_clock_positive_derivative b q t 0 D H'
  exact neg_nonneg.mp HH

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_actual_causal_limit_preserves_clock_chord
#print axioms EMClassification.Tod4.actualS1_actual_limit_clock_positive_derivative
#print axioms EMClassification.Tod4.actualS1_actual_limit_derivative_in_original_future_cone