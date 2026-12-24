import TOD4_GRAPH_APPENDIX_ACTUAL_COMPACT_H2_APPROXIMATION
import TOD4_GRAPH_APPENDIX_ACTUAL_MOLLIFIER_UNIFORM_HOLDER_R2

/-! Pick the canonical compact H² approximation by one shrinking
kernel. Its 1-jet converges uniformly and its actual second
derivatives converge strongly L². The mixed nonlinear
coefficients and the weak Hessian therefore see the same sequence. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Metric TopologicalSpace ContinuousLinearMap
open EMClassification.Tod3.SpinWeak
open scoped Topology BigOperators ContDiff Convolution
noncomputable section

set_option maxHeartbeats 1600000 in
theorem actualGraph_same_mollifiers_uniform_first_jet_strong_Hessian
    (u : SpaceModel→ℝ) (v : Ix3→SpaceModel→ℝ) (w : Ix3→Ix3→SpaceModel→ℝ)
    (uc : HasCompactSupport u)
    (ui : Integrable u volume) (vi : ∀ j,Integrable (v j) volume)
    (wi : ∀ i j,Integrable (w i j) volume)
    (w₂ : ∀ i j,Integrable (fun x=>(w i j x)^2) volume)
    (uv : ∀ j,TestedWeakDerivative volume ⊤ (endUnitAxis j) u (v j))
    (vw : ∀ i j,TestedWeakDerivative volume ⊤ (endUnitAxis i) (v j) (w i j))
    (α C : ℝ) (hα : 0<α) (hC : 0≤C)
    (uH : ∀ x y,|u x-u y|≤C*‖x-y‖^α)
    (vH : ∀ j x y,|v j x-v j y|≤C*‖x-y‖^α) :
    let U := fun n=>realMollification volume ((actualGraphShrinkingKernel n).normed volume) u
    (∀ n,ContDiff ℝ ∞ (U n) ∧ HasCompactSupport (U n)) ∧
    TendstoUniformly U u atTop ∧
    (∀ j,TendstoUniformly (fun n=>graphDir (endUnitAxis j) (U n)) (v j) atTop) ∧
    ∀ i j,Tendsto (fun n=>∫ x,(graphCoreHessian (U n) x i j-w i j x)^2) atTop (𝓝 0) := by
  intro U
  let φ := actualGraphShrinkingKernel
  let m := fun n f=>realMollification volume ((φ n).normed volume) f
  have c (n : ℕ) : ContDiff ℝ ∞ ((φ n).normed (volume : Measure SpaceModel)) := (φ n).contDiff_normed
  have k (n : ℕ) : HasCompactSupport ((φ n).normed (volume : Measure SpaceModel)) := (φ n).hasCompactSupport_normed
  have D (n : ℕ) (j : Ix3) : graphDir (endUnitAxis j) (U n)=m n (v j) :=
    funext (tested_derivative_mollifies (endUnitAxis j) ui (c n) (k n) (uv j))
  have DD (n : ℕ) (x : SpaceModel) (i j : Ix3) :
      graphCoreHessian (U n) x i j=m n (w i j) x := by
    unfold graphCoreHessian
    rw [D]
    exact tested_derivative_mollifies (endUnitAxis i) (vi j) (c n) (k n) (vw i j) x
  refine ⟨fun n=>⟨(k n).contDiff_convolution_right (lsmul ℝ ℝ) ui.locallyIntegrable (c n),
    uc.convolution (lsmul ℝ ℝ) (k n)⟩,
    actualGraph_shrinking_kernel_uniform_Holder u ui α C hα hC uH,?_,?_⟩
  · intro j
    simp_rw [D]
    exact actualGraph_shrinking_kernel_uniform_Holder (v j) (vi j) α C hα hC (vH j)
  · intro i j
    simp_rw [DD]
    have h := actualGraph_shrinking_kernel_limits
    exact (actualGraph_normalized_mollification_strong_L2 φ 2 h.1 h.2 (w i j) (wi i j) (w₂ i j)).2

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGraph_same_mollifiers_uniform_first_jet_strong_Hessian
