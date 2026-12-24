import TOD4_GRAPH_ACTUAL_FILLING_NATIVE_POSITIVE_PRESSURE_TWO_DERIVATIVES_R3
import TOD4_GRAPH_ACTUAL_FILLING_NATIVE_C2_MIXED_PARAMETER_FLUX_R4

/-! The actual pointwise linear-current derivative identifies the
derivative of the same written flux divergence, without treating
differentiation in y and in slope as interchangeable by definition. -/
namespace EMClassification.Tod4
open Set Filter Function TopologicalSpace Metric
open EMClassification.Tod3.SpinWeak
open scoped Topology ContDiff BigOperators
noncomputable section

set_option maxHeartbeats 1700000 in
theorem actualFilling_mixed_flux_retains_original_pointwise_linear_current_on_axis
    (q₀ q₁ p₀ p₁ p₂ L : SpaceModel→ℝ) (x : SpaceModel) (i : Ix3)
    (Dq₀ : DifferentiableAt ℝ q₀ x) (Dq₁ : DifferentiableAt ℝ q₁ x)
    (Dp₀ : DifferentiableAt ℝ p₀ x) (Dp₁ : DifferentiableAt ℝ p₁ x) (Dp₂ : DifferentiableAt ℝ p₂ x)
    (hp : ∀ᶠ y in 𝓝 x,0<p₀ y)
    (eq : ∀ᶠ y in 𝓝 x,HasDerivAt
      (fun t=>actualFillingRayAffine q₀ q₁ t y*actualFillingPressureRoot (actualFillingRayQuadratic p₀ p₁ p₂ t y))
      (L y) 0) :
    HasDerivAt (fun t=>chartDirectional (endUnitAxis i)
      (fun y=>actualFillingRayAffine q₀ q₁ t y*actualFillingPressureRoot (actualFillingRayQuadratic p₀ p₁ p₂ t y)) x)
      (chartDirectional (endUnitAxis i) L x) 0 := by
  let r := actualFillingPressureRoot
  let d := actualFillingPressureRootD
  let F := fun y=>q₁ y*r (p₀ y)+q₀ y*d (p₀ y)*p₁ y
  obtain ⟨R,d₂,S⟩ := actualFilling_positive_pressure_has_same_two_root_derivatives (p₀ x) hp.self_of_nhds
  have H := actualFilling_compact_flux_commutes_parameter_derivative_with_written_axis
    q₀ q₁ p₀ p₁ p₂ x i Dq₀ Dq₁ Dp₀ Dp₁ Dp₂ r d d₂ R S
  have E : F=ᶠ[𝓝 x] L := by
    filter_upwards [hp,eq] with y Y HY
    have P := actualFilling_ray_quadratic_derivative_at_actual_zero p₀ p₁ p₂ y
    have Q := actualFilling_ray_affine_derivative_at_actual_zero q₀ q₁ y
    have h₀ : actualFillingRayQuadratic p₀ p₁ p₂ 0 y=p₀ y := by simp [actualFillingRayQuadratic]
    have h₁ : actualFillingRayAffine q₀ q₁ 0 y=q₀ y := by simp [actualFillingRayAffine]
    have rr := actualFilling_positive_pressure_has_exact_root_derivative (p₀ y) Y
    have rr' : HasDerivAt r (d (p₀ y)) (actualFillingRayQuadratic p₀ p₁ p₂ 0 y) := by
      rw [h₀]
      exact rr
    have Z := Q.mul (rr'.comp 0 P)
    change HasDerivAt _ (q₁ y*r (actualFillingRayQuadratic p₀ p₁ p₂ 0 y)+
      actualFillingRayAffine q₀ q₁ 0 y*(d (p₀ y)*p₁ y)) 0 at Z
    rw [h₀,h₁,←mul_assoc] at Z
    exact Z.unique HY
  have W : chartDirectional (endUnitAxis i) F x=chartDirectional (endUnitAxis i) L x := by
    unfold chartDirectional
    rw [E.fderiv_eq]
  exact H.congr_deriv W

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualFilling_mixed_flux_retains_original_pointwise_linear_current_on_axis