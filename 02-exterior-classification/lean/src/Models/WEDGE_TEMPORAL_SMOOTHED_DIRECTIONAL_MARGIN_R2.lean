import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Tactic

/-! C30R L1680–1688. After true tangent-space parallel transport
the two changed variables use one probability measure. Positivity
of the averaged directional derivative costs no differentiability
or continuity of the raw value function. -/
namespace EMClassification.WedgeEdge
open Filter Set MeasureTheory
open scoped Topology
noncomputable section
set_option autoImplicit false

theorem temporal_actual_averaged_increment
    {Z:Type*} [MeasurableSpace Z] (ν:Measure Z) [IsProbabilityMeasure ν]
    (T:ℝ→Z→ℝ) (t ε:ℝ)
    (I₀:Integrable (T 0) ν) (Iₜ:Integrable (T t) ν)
    (samePaths:∀ᵐ z ∂ν,T 0 z+ε*t≤T t z) :
    (∫ z,T 0 z ∂ν)+ε*t≤∫ z,T t z ∂ν := by
  have pos := integral_mono_ae (I₀.add (integrable_const (ε*t))) Iₜ samePaths
  change (∫ z,T 0 z+ε*t ∂ν)≤∫ z,T t z ∂ν at pos
  rwa [integral_add I₀ (integrable_const _),integral_const,probReal_univ,one_smul] at pos

theorem temporal_actual_averaged_derivative_nonzero
    {Z:Type*} [MeasurableSpace Z] (ν:Measure Z) [IsProbabilityMeasure ν]
    (T:ℝ→Z→ℝ) (d ε:ℝ) (I₀:Integrable (T 0) ν)
    (S:∀ᶠ t in 𝓝[>] (0:ℝ),Integrable (T t) ν ∧
      ∀ᵐ z ∂ν,T 0 z+ε*t≤T t z)
    (D:HasDerivAt (fun t=>∫ z,T t z ∂ν) d 0) :
    ε≤d := by
  let A := fun t=>∫ z,T t z ∂ν
  have L : Tendsto (slope A 0) (𝓝[>] (0:ℝ)) (𝓝 d) :=
    D.tendsto_slope.mono_left (nhdsWithin_mono _ (fun _ hx=>ne_of_gt hx))
  have P : ∀ᶠ t in 𝓝[>] (0:ℝ),0<t := self_mem_nhdsWithin
  have H : ∀ᶠ t in 𝓝[>] (0:ℝ),ε≤slope A 0 t := by
    filter_upwards [S,P] with t hT ht
    have h := temporal_actual_averaged_increment ν T t ε I₀ hT.1 hT.2
    change A 0+ε*t≤A t at h
    rw [slope_def_field,sub_zero]
    exact (le_div_iff₀ ht).2 (by linarith only [h])
  exact ge_of_tendsto L H

end
end EMClassification.WedgeEdge
#print axioms EMClassification.WedgeEdge.temporal_actual_averaged_increment
#print axioms EMClassification.WedgeEdge.temporal_actual_averaged_derivative_nonzero
