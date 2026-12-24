import TOD6_HORIZON_SOBOLEV_THREE_R2
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

open Set Filter Function MeasureTheory
open scoped Topology ENNReal
namespace EMClassification
noncomputable section
variable {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]

/-- Quantitative smooth Sobolev estimates survive the dominated
approximation in the exact Euclidean Lp seminorms, not in a proxy
moment topology. -/
theorem horizon_eLpNorm_dominated_limit
    (μ : Measure X) {p : NNReal} (hp : p ≠ 0)
    (u : ℕ → X → E) (u₀ : X → E) (B : X → ℝ≥0∞)
    (hMeas : ∀ n, AEStronglyMeasurable (u n) μ)
    (hMeas₀ : AEStronglyMeasurable u₀ μ)
    (hBound : ∀ n, ∀ᵐ x ∂μ, (‖u n x‖ₑ ^ (p:ℝ)) ≤ B x)
    (hFin : (∫⁻ x, B x ∂μ) ≠ ∞)
    (hLim : ∀ᵐ x ∂μ, Tendsto (fun n => u n x) atTop (𝓝 (u₀ x))) :
    Tendsto (fun n => eLpNorm (u n) p μ) atTop (𝓝 (eLpNorm u₀ p μ)) := by
  let φ := fun v : E => ‖v‖ₑ ^ (p:ℝ)
  have hφ : Continuous φ := ENNReal.continuous_rpow_const.comp continuous_enorm
  have hMe (n : ℕ) : AEMeasurable (fun x => φ (u n x)) μ :=
    hφ.measurable.comp_aemeasurable (hMeas n).aemeasurable
  have hL : ∀ᵐ x ∂μ, Tendsto (fun n => φ (u n x)) atTop (𝓝 (φ (u₀ x))) :=
    hLim.mono (fun x hx => (hφ.tendsto (u₀ x)).comp hx)
  have hInt := tendsto_lintegral_of_dominated_convergence' B hMe hBound hFin hL
  have hPow : Continuous (fun y : ℝ≥0∞ => y ^ (1/(p:ℝ))) := ENNReal.continuous_rpow_const
  have hT := (hPow.tendsto _).comp hInt
  have hSeq : (fun n => (∫⁻ x, φ (u n x) ∂μ) ^ (1/(p:ℝ))) =
      fun n => eLpNorm (u n) p μ := by
    funext n
    exact (eLpNorm_nnreal_eq_lintegral hp (hMeas n)).symm
  have hTar : (∫⁻ x, φ (u₀ x) ∂μ) ^ (1/(p:ℝ)) = eLpNorm u₀ p μ :=
    (eLpNorm_nnreal_eq_lintegral hp hMeas₀).symm
  change Tendsto (fun n => (∫⁻ x, φ (u n x) ∂μ) ^ (1/(p:ℝ))) atTop
      (𝓝 ((∫⁻ x, φ (u₀ x) ∂μ) ^ (1/(p:ℝ)))) at hT
  rwa [hSeq,hTar] at hT

end
end EMClassification
#print axioms EMClassification.horizon_eLpNorm_dominated_limit