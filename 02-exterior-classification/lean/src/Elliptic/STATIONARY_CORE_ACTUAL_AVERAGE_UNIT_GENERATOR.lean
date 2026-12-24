import TOD4_STATIONARY_CORE_ACTUAL_DIFFERENTIATED_AVERAGE
import TOD2_WEDGE_ACTUAL_STATIONARY_TEMPORAL_AVERAGE_DERIVATIVE_R3

/-! The derivative of the true compact-tube average on the
original stationary vector equals one. The normalization also
forces positive total cone weight, as the generator component
has a finite bound on the original compact tube. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory ContinuousLinearMap
open scoped Topology Interval
noncomputable section

theorem actualStationary_same_core_average_generator_component_one
    {M : Type*} (φ : StationaryFlow M) (V : M→ℝ) (p : M) (H : ℝ)
    (C : Continuous (fun s : ℝ=>V (φ.eval s p)))
    (low : V (φ.eval (-H) p)=0) (high : V (φ.eval H p)=1)
    (U : SpaceTimeModel→ℝ) (D : SpaceTimeModel→L[ℝ]ℝ) (x T : SpaceTimeModel)
    (a : ℝ→SpaceTimeModel) (a₀ : a 0=x) (aD : HasDerivAt a T 0)
    (hU : HasFDerivAt U D x)
    (read : (U∘a)=ᶠ[𝓝 (0:ℝ)]
      (fun t : ℝ=>∫ s in -H..H,V (φ.eval s (φ.eval t p)))) :
    D T=1 := by
  have J : HasFDerivAt U D (a 0) := a₀.symm ▸ hU
  have K := J.comp_hasDerivAt (0:ℝ) aD
  have h := original_actual_stationary_average_reads_same_generator φ V p H C low high
  exact K.unique (h.congr_of_eventuallyEq read)

theorem actualStationary_unit_generator_forces_positive_total_cone_weight
    {S : Type*} [MeasurableSpace S] (μ : Measure S) (w b : S→ℝ) (C : ℝ)
    (W : Integrable w μ) (J : Integrable (fun s=>w s*b s) μ) (C₀ : 0≤C)
    (positive : ∀ᵐ s ∂μ,0≤w s) (price : ∀ᵐ s ∂μ,b s≤C)
    (unit : (∫ s,w s*b s ∂μ)=1) :
    0<∫ s,w s ∂μ := by
  have H : ∀ᵐ s ∂μ,w s*b s≤C*w s := by
    filter_upwards [positive,price] with s S P
    exact (mul_le_mul_of_nonneg_left P S).trans_eq (mul_comm _ _)
  have j := integral_mono_ae J (W.const_mul C) H
  rw [unit,integral_const_mul] at j
  by_contra! No
  have E := mul_nonpos_of_nonneg_of_nonpos C₀ No
  linarith only [j,E]

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualStationary_same_core_average_generator_component_one
#print axioms EMClassification.Tod4.actualStationary_unit_generator_forces_positive_total_cone_weight
