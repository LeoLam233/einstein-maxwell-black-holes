import TOD4_GRAPH_ACTUAL_FILLING_MEAN_ZERO_PHYSICAL_TEST_R2
import TOD4_GRAPH_ACTUAL_FILLING_SMOOTH_CORE_LINEAR_JET_R10

/-! The actual compact test height has precisely the written
compact-chart gradient, and its gradient in all other chart
slots is zero wherever that same physical test is locally zero. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory TopologicalSpace
open EMClassification.Tod3.SpinWeak EMClassification.Tod3.SpinClifford
open scoped Topology Manifold ContDiff BigOperators
noncomputable section
variable {B : Type*} [TopologicalSpace B]

theorem actualFilling_zero_lift_native_chart_gradient_exact
    (e : OpenPartialHomeomorph B SpaceModel) (φ : SpaceModel→ℝ)
    (x : B) (hx : x∈e.source) (i : Ix3) :
    actualFillingChartGradient e (actualFillingZeroLift e φ) x i=
      chartDirectional (endUnitAxis i) φ (e x) := by
  classical
  have h : (actualFillingZeroLift e φ ∘ e.symm)=ᶠ[𝓝 (e x)] φ := by
    filter_upwards [e.open_target.eventually_mem (e.map_source hx)] with y yt
    change actualFillingZeroLift e φ (e.symm y)=φ y
    unfold actualFillingZeroLift
    rw [piecewise_eq_of_mem _ _ _ (e.map_target yt)]
    exact congrArg φ (e.right_inv yt)
  unfold actualFillingChartGradient chartDirectional
  rw [ite_eq_left hx,h.fderiv_eq]

theorem actualFilling_any_native_chart_gradient_zero_of_local_constant
    (e : OpenPartialHomeomorph B SpaceModel) (v : B→ℝ) (x : B) (c : ℝ)
    (h : v=ᶠ[𝓝 x] fun _=>c) (i : Ix3) :
    actualFillingChartGradient e v x i=0 := by
  classical
  by_cases hx : x∈e.source
  · have T : Tendsto e.symm (𝓝 (e x)) (𝓝 x) := by
      have C := e.continuousOn_symm.continuousAt (e.open_target.mem_nhds (e.map_source hx))
      change Tendsto e.symm (𝓝 (e x)) (𝓝 (e.symm (e x))) at C
      rwa [e.left_inv hx] at C
    have E : (v ∘ e.symm)=ᶠ[𝓝 (e x)] fun _=>c := h.comp_tendsto T
    unfold actualFillingChartGradient chartDirectional
    rw [ite_eq_left hx,E.fderiv_eq,(hasFDerivAt_const (𝕜:=ℝ) c (e x)).fderiv,zero_apply]
  · unfold actualFillingChartGradient
    rw [ite_eq_right hx]

theorem actualFilling_native_chart_test_has_zero_jets_off_same_support
    (e : OpenPartialHomeomorph B SpaceModel) (v : B→ℝ) (x : B)
    (hx : x∉tsupport v) (i : Ix3) :
    actualFillingChartGradient e v x i=0 := by
  have E : v=ᶠ[𝓝 x] fun _=>0 :=
    ((isClosed_tsupport v).isOpen_compl.eventually_mem hx).mono
      (fun y hy=>image_eq_zero_of_notMem_tsupport hy)
  exact actualFilling_any_native_chart_gradient_zero_of_local_constant e v x 0 E i

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualFilling_zero_lift_native_chart_gradient_exact
#print axioms EMClassification.Tod4.actualFilling_any_native_chart_gradient_zero_of_local_constant
#print axioms EMClassification.Tod4.actualFilling_native_chart_test_has_zero_jets_off_same_support
