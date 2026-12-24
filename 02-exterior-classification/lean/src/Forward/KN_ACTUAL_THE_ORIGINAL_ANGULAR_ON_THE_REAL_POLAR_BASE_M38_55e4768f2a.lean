import TOD2_FORWARD_KN_ACTUAL_ORIGINAL_ROUND_TRANSFORMED_METRIC_PRIMITIVE_AND_TWO_REAL_FIELDS_RECOVER_THE_FULL_DIMENSIONFUL_CLASSIFICATION_M33
import TOD2_FORWARD_KN_ACTUAL_THE_NORMALIZED_POLAR_BASE_AND_MASS_LATITUDE_TANGENT_MAP_ARE_ONE_GENUINE_SMOOTH_COORDINATE_CHANGE_M37

/-! Freeze only algebraic values after the original differential
equations have been evaluated in the honest normalized polar base.
The nonconstant change of latitude is not slipped into the field
equations as a constant orthonormal frame. -/
namespace EMClassification.Tod3.Recovery
open Set Filter Inverse KNConverse StationaryTransform StationaryRicci Tod4
open scoped Topology ContDiff Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3800000
local notation "E" => SpaceTimeModel

theorem kn_actual_forward_round_inverse_uses_only_point_values_after_the_genuine_polar_equations
    (g:Cov2) (U Φ:E→ℂ) (F B:E→Two) (w:ℝ→E→Inverse.V4) (x:E) (N r a θ φ β:ℝ):
    KnActualForwardRoundSliceAt g U Φ F B w x N r a θ φ β ↔
      KnActualForwardRoundSliceAt (fun _=>g x) (fun _=>U x) (fun _=>Φ x) (fun _=>F x) (fun _=>B x)
        (fun t _=>w t x) 0 N r a θ φ β := by
  constructor <;> rintro ⟨p,q,w₀,h₀,d₁,d₂,e₁,e₂⟩ <;> exact ⟨p,q,w₀,h₀,d₁,d₂,e₁,e₂⟩

theorem kn_actual_the_genuine_normalized_polar_electrovac_supplies_the_point_values_at_each_native_dimensionful_latitude
    (m:ℝ) (mp:0<m) (z:E) (Q:axisRead 2 z∈Ioo (-1:ℝ) 1)
    (g:Cov2) (F:E→Two) (U Φ:E→ℂ) (B:E→Two) (w:ℝ→E→Inverse.V4) (N a β:ℝ):
    let κ:=knActualUnitPolarToNativeQ m
    let ψ:=knActualNativeQToUnitPolar m
    let y:=ψ z
    KnActualForwardRoundSliceAt (g∘κ) U Φ (F∘κ) B w y N (axisRead 1 y) a (axisRead 2 y) (axisRead 3 y) β →
      KnActualForwardRoundSliceAt g (U∘ψ) (Φ∘ψ) F (B∘ψ) (fun t=>w t∘ψ) z N
        (axisRead 1 z/m) a (Real.arccos (-(axisRead 2 z))) (axisRead 3 z) β := by
  intro κ ψ y read
  rw [kn_actual_forward_round_inverse_uses_only_point_values_after_the_genuine_polar_equations] at read ⊢
  have yz:κ y=z:=(kn_actual_true_dimensionless_polar_chart_reaches_each_native_nonpolar_point_with_its_original_jacobian m mp z Q).1
  simp only [Function.comp_apply,yz] at read
  exact read

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_the_genuine_normalized_polar_electrovac_supplies_the_point_values_at_each_native_dimensionful_latitude
