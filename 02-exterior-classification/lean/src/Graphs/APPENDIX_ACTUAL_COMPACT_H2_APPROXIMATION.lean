import TOD4_GRAPH_APPENDIX_ACTUAL_MOLLIFICATION_STRONG_L2_R2
import TOD4_GRAPH_APPENDIX_ACTUAL_SMOOTH_TEST_AE_READ
import TOD4_SCHAUDER_ACTUAL_HESSIAN_FULL_TRACE_L2_R2

/-! The original compact H² function has a single sequence of
compact C∞ functions whose value, genuine first derivatives and
genuine second derivatives all converge to the same weak slots. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Metric TopologicalSpace ContinuousLinearMap
open EMClassification.Tod3.SpinWeak
open scoped Topology BigOperators ContDiff Convolution
noncomputable section

theorem actualGraph_compact_H2_same_smooth_approximation
    (u : SpaceModel→ℝ) (v : Ix3→SpaceModel→ℝ) (w : Ix3→Ix3→SpaceModel→ℝ)
    (uc : HasCompactSupport u)
    (ui : Integrable u volume) (vi : ∀ j,Integrable (v j) volume)
    (wi : ∀ i j,Integrable (w i j) volume)
    (u₂ : Integrable (fun x=>u x^2) volume) (v₂ : ∀ j,Integrable (fun x=>(v j x)^2) volume)
    (w₂ : ∀ i j,Integrable (fun x=>(w i j x)^2) volume)
    (uv : ∀ j,TestedWeakDerivative volume ⊤ (endUnitAxis j) u (v j))
    (vw : ∀ i j,TestedWeakDerivative volume ⊤ (endUnitAxis i) (v j) (w i j)) :
    ∃ U : ℕ→SpaceModel→ℝ,
      (∀ n,ContDiff ℝ ∞ (U n) ∧ HasCompactSupport (U n)) ∧
      Tendsto (fun n=>∫ x,(U n x-u x)^2) atTop (𝓝 0) ∧
      (∀ j,Tendsto (fun n=>∫ x,(graphDir (endUnitAxis j) (U n) x-v j x)^2) atTop (𝓝 0)) ∧
      ∀ i j,Tendsto (fun n=>∫ x,(graphCoreHessian (U n) x i j-w i j x)^2) atTop (𝓝 0) := by
  let φ := actualGraphShrinkingKernel
  let m := fun n f=>realMollification volume ((φ n).normed volume) f
  let U := fun n=>m n u
  have c (n : ℕ) : ContDiff ℝ ∞ ((φ n).normed (volume : Measure SpaceModel)) := (φ n).contDiff_normed
  have k (n : ℕ) : HasCompactSupport ((φ n).normed (volume : Measure SpaceModel)) := (φ n).hasCompactSupport_normed
  have e₁ (n : ℕ) (j : Ix3) : graphDir (endUnitAxis j) (U n)=m n (v j) :=
    funext (tested_derivative_mollifies (endUnitAxis j) ui (c n) (k n) (uv j))
  have e₂ (n : ℕ) (x : SpaceModel) (i j : Ix3) : graphCoreHessian (U n) x i j=m n (w i j) x := by
    unfold graphCoreHessian
    rw [e₁]
    exact tested_derivative_mollifies (endUnitAxis i) (vi j) (c n) (k n) (vw i j) x
  have hφ := actualGraph_shrinking_kernel_limits
  have H (f : SpaceModel→ℝ) (fi : Integrable f volume) (f₂ : Integrable (fun x=>f x^2) volume) :
      Tendsto (fun n=>∫ x,(m n f x-f x)^2) atTop (𝓝 0) :=
    (actualGraph_normalized_mollification_strong_L2 φ 2 hφ.1 hφ.2 f fi f₂).2
  refine ⟨U,fun n=>⟨(k n).contDiff_convolution_right (lsmul ℝ ℝ) ui.locallyIntegrable (c n),
    uc.convolution (lsmul ℝ ℝ) (k n)⟩,H u ui u₂,?_,?_⟩
  · intro j
    simp_rw [e₁]
    exact H (v j) (vi j) (v₂ j)
  · intro i j
    simp_rw [e₂]
    exact H (w i j) (wi i j) (w₂ i j)

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGraph_compact_H2_same_smooth_approximation
