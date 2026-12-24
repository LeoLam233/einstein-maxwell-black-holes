import TOD4_TOD5_S1_ACTUAL_THE_SMOOTH_FIXED_CLOCK_READ_IS_THE_ACTUAL_SHORT_TRANSVERSE_CHART_CHANGE
import TOD4_S1_ACTUAL_SUPPORTED_FINITE_SMOOTHING_SAME_STRICT_CONORMAL_R3

namespace EMClassification.Tod4
open Set Filter Function Topology
open scoped Topology ContDiff
noncomputable section

/-- On receiving short-product charts the original first clock is
unchanged. The same scalar smoothing contribution therefore has the
same physical conormal under the true fixed-clock transverse switch,
rather than an independently identified chart derivative. -/
theorem actualS1_same_height_under_the_actual_fixed_clock_transverse_switch_has_the_same_conormal_on_the_written_moved_vector
    (a : SpaceModel→SpaceModel) (u₁ u₂ : SpaceModel→ℝ) (x v : SpaceModel) (t : ℝ)
    (A : DifferentiableAt ℝ a x)
    (U : DifferentiableAt ℝ u₂ (a x))
    (read : u₁ =ᶠ[𝓝 x] u₂∘a) :
    t-fderiv ℝ u₁ x v =
      t-fderiv ℝ u₂ (a x) (fderiv ℝ a x v) := by
  have D := (U.hasFDerivAt.comp x A.hasFDerivAt).congr_of_eventuallyEq read
  rw [D.fderiv,ContinuousLinearMap.comp_apply]

/-- A smooth bump times a chart-local smoother has an honest smooth
global extension by zero in the receiving base frame. The conormal
computation of the supported finite partition then uses that same
physical derivative. -/
theorem actualS1_supported_chart_switch_preserves_the_true_written_product_jet
    (χ u₁ u₂ : SpaceModel→ℝ) (a : SpaceModel→SpaceModel) (x v : SpaceModel)
    (A : DifferentiableAt ℝ a x) (U : DifferentiableAt ℝ u₂ (a x))
    (C : DifferentiableAt ℝ χ x) (E : u₁ =ᶠ[𝓝 x] u₂∘a) :
    fderiv ℝ (fun y=>χ y*u₁ y) x v =
      χ x*fderiv ℝ u₂ (a x) (fderiv ℝ a x v)+(fderiv ℝ χ x v)*u₁ x := by
  have D := (U.hasFDerivAt.comp x A.hasFDerivAt).congr_of_eventuallyEq E
  have W := (C.hasFDerivAt.mul D).fderiv
  rw [show fderiv ℝ (fun y=>χ y*u₁ y) x=_ from W]
  simp only [_root_.add_apply,_root_.smul_apply,ContinuousLinearMap.comp_apply,smul_eq_mul]
  ring

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_same_height_under_the_actual_fixed_clock_transverse_switch_has_the_same_conormal_on_the_written_moved_vector
#print axioms EMClassification.Tod4.actualS1_supported_chart_switch_preserves_the_true_written_product_jet
