import TOD6_HORIZON_GRAPH_FLUX_LOCAL
import Mathlib.MeasureTheory.Integral.Bochner.Basic

open Set Filter Function MeasureTheory
open scoped BigOperators
namespace EMClassification
noncomputable section
variable {X ι : Type*} [MeasurableSpace X] [Fintype ι]

/-- The comparison graph satisfies the exact weak supersolution
inequality with the drift still inside divergence. The flux
difference is the original integral of its height derivative,
not an independent lower-order term. -/
theorem horizon_graph_difference_weak_local
    (μ : Measure X) (A : X → ι → ℝ → ι → ℝ) (C : X → ι → ℝ → ℝ)
    (b w : X → ℝ) (db dw Dψ : X → ι → ℝ)
    (O : X → Set ℝ)
    (hSeg : ∀ x θ, θ ∈ uIcc (0:ℝ) 1 → b x+θ*(w x-b x) ∈ O x)
    (hA : ∀ x i j y, y ∈ O x → ContDiffAt ℝ 1 (fun u => A x i u j) y)
    (hC : ∀ x i y, y ∈ O x → ContDiffAt ℝ 1 (C x i) y) :
    let F := fun z dz x => ∑ i, ((∑ j, A x i (z x) j*dz x j)+C x i (z x))*Dψ x i
    let drift := fun x i => ∫ θ in (0:ℝ)..1,
      (∑ j, deriv (fun u => A x i u j) (b x+θ*(w x-b x)) * dw x j) +
      deriv (C x i) (b x+θ*(w x-b x))
    Integrable (F b db) μ → Integrable (F w dw) μ →
    (∫ x, F b db x ∂μ) ≤ 0 → (∫ x, F w dw x ∂μ) = 0 →
    0 ≤ ∫ x, ∑ i, ((∑ j, A x i (b x) j*(dw x j-db x j)) +
            drift x i*(w x-b x))*Dψ x i ∂μ := by
  dsimp only
  intro hB hW hSub hSol
  have hEq (x : X) :
      (∑ i, ((∑ j, A x i (w x) j*dw x j)+C x i (w x))*Dψ x i) -
      (∑ i, ((∑ j, A x i (b x) j*db x j)+C x i (b x))*Dψ x i) =
      ∑ i, ((∑ j, A x i (b x) j*(dw x j-db x j)) +
        (∫ θ in (0:ℝ)..1, (∑ j, deriv (fun u => A x i u j) (b x+θ*(w x-b x)) * dw x j) +
          deriv (C x i) (b x+θ*(w x-b x)))*(w x-b x))*Dψ x i := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [← sub_mul]
    rw [horizonGraph_flux_difference_local (A x i) (C x i) (b x) (w x) (db x) (dw x)
      (O x) (hSeg x) (hA x i) (hC x i)]
  rw [← integral_congr_ae (Eventually.of_forall hEq),integral_sub hW hB,hSol]
  linarith only [hSub]

end
end EMClassification
#print axioms EMClassification.horizon_graph_difference_weak_local

