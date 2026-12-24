import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Comp
open Set Filter Function Metric
open scoped Topology
namespace EMClassification
noncomputable section
variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- A smooth algebraic observable has a common derivative price on
one neighborhood of its actual limiting arguments. Composing a path of
metric/form data does not require differentiating any sampled frames. -/
theorem other_end_actual_continuous_derivative_near_fixed_limit_pays_chain
    (F : E → ℝ) (p : E)
    (hReg : ∀ᶠ y in 𝓝 p, DifferentiableAt ℝ F y)
    (hD : ContinuousAt (fun y => ‖fderiv ℝ F y‖) p) :
    ∃ r > 0, ∃ C > 0, ∀ (G : X → E) (x : X), G x ∈ ball p r →
      ∀ (K : ℝ), DifferentiableAt ℝ G x → ‖fderiv ℝ G x‖ ≤ K →
      DifferentiableAt ℝ (F ∘ G) x ∧ ‖fderiv ℝ (F ∘ G) x‖ ≤ C*K := by
  let C := ‖fderiv ℝ F p‖ + 1
  have hC : 0 < C := by dsimp [C]; positivity
  have hLt : ‖fderiv ℝ F p‖ < C := by dsimp [C]; linarith
  have hNear : ∀ᶠ y in 𝓝 p, ‖fderiv ℝ F y‖ < C := hD (Iio_mem_nhds hLt)
  obtain ⟨r,hr,hBall⟩ := Metric.mem_nhds_iff.mp (hReg.and hNear)
  refine ⟨r,hr,C,hC,?_⟩
  intro G x hX K hG hK
  obtain ⟨hf,hfB⟩ := hBall hX
  refine ⟨hf.comp x hG,?_⟩
  rw [(hf.hasFDerivAt.comp x hG.hasFDerivAt).fderiv]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul hfB.le hK (norm_nonneg _) hC.le)

end
end EMClassification
#print axioms EMClassification.other_end_actual_continuous_derivative_near_fixed_limit_pays_chain