import TOD6_HORIZON_SOBOLEV_THREE_R2
import TOD6_HORIZON_MOSER_ACTUAL_POWER_FLUX_BOUND_R3
import TOD6_HORIZON_MOSER_WEAK_TO_POWER_ENERGY

open Set Filter Function MeasureTheory
open scoped Topology
namespace EMClassification
noncomputable section

/-- Caccioppoli for the original nonnegative squared-cutoff power
test, in actual Fréchet norms and retaining the entire bounded drift. -/
theorem horizon_moser_actual_power_energy
    (μ : Measure SpaceModel) (η z : SpaceModel → ℝ) (p : ℕ)
    (hη : Differentiable ℝ η) (hz : Continuous z)
    (hη₀ : ∀ x, 0 ≤ η x)
    (hPlus : ∀ᵐ x ∂μ, DifferentiableAt ℝ (fun y => max 0 (z y)) x)
    (AD J : SpaceModel → SpaceModel) (B : SpaceModel → ℝ)
    {c M J₀ C : ℝ} (hc : 0 < c) (hJ₀ : 0 ≤ J₀)
    (hCoer : ∀ᵐ x ∂μ, c*‖fderiv ℝ z x‖^2-C ≤ B x)
    (hAcc : ∀ᵐ x ∂μ, 0 ≤ inner ℝ (AD x) (horizonWrittenDualVector (fderiv ℝ z x)) ∧
      ‖AD x‖ ≤ M*‖fderiv ℝ z x‖ ∧ ‖J x‖ ≤ J₀) :
    let W := fun x => 1+max 0 (z x)
    let ψ := fun x => η x^2*W x^p
    let Z := fun x => ‖fderiv ℝ z x‖
    let D := fun x => ‖fderiv ℝ η x‖
    let Q := fun x => -inner ℝ (AD x+J x) (horizonWrittenDualVector (fderiv ℝ ψ x))
    Integrable (fun x => W x^p*η x^2*Z x^2) μ →
    Integrable (fun x => W x^p*η x^2) μ →
    Integrable (fun x => W x^p*D x^2) μ →
    Integrable Q μ → Integrable (fun x => W x^p*η x^2*B x) μ →
    (0 ≤ ∫ x, Q x-ψ x*B x ∂μ) →
    (c/2)*(∫ x, W x^p*η x^2*Z x^2 ∂μ) ≤
      (C+J₀+((p:ℝ)*J₀)^2/c)*(∫ x, W x^p*η x^2 ∂μ) +
       (4*M^2/c+J₀)*(∫ x, W x^p*D x^2 ∂μ) := by
  dsimp only
  intro hZ hCut hD hQ hB hWeak
  let W := fun x => 1+max 0 (z x)
  let ψ := fun x => η x^2*W x^p
  let Q := fun x => -inner ℝ (AD x+J x) (horizonWrittenDualVector (fderiv ℝ ψ x))
  let Z := fun x => ‖fderiv ℝ z x‖
  let D := fun x => ‖fderiv ℝ η x‖
  have hW (x : SpaceModel) : 0 ≤ W x := add_nonneg zero_le_one (le_max_left _ _)
  have hF : ∀ᵐ x ∂μ, Q x ≤ W x^p*(2*M*η x*Z x*D x+2*J₀*η x*D x+(p:ℝ)*J₀*η x^2*Z x) := by
    filter_upwards [hPlus,hAcc] with x hx hA
    exact horizon_moser_actual_power_flux_bound η z p (hη x) hz.continuousAt hx
      (hη₀ x) (AD x) (J x) hA.1 hA.2.1 hA.2.2
  have hWeak' : 0 ≤ ∫ x, Q x-W x^p*η x^2*B x ∂μ := by
    simpa only [ψ,W,Q,mul_comm] using hWeak
  exact horizon_moser_power_energy_of_weak_coercive μ hc hJ₀ (fun x => W x^p)
    η Z D Q B (Eventually.of_forall (fun x => pow_nonneg (hW x) _)) hZ hCut hD hQ hB hCoer hWeak' hF

end
end EMClassification
#print axioms EMClassification.horizon_moser_actual_power_energy