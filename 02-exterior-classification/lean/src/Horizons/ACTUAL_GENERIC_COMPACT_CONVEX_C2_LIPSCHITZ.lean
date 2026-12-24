import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Operations

open Set Filter Function Metric
open scoped Topology ContDiff
namespace EMClassification
noncomputable section

/-- Compact convex control of a Banach-valued map and its first
derivative. It applies to the full physical Christoffel operator. -/
theorem horizon_local_compact_convex_C2_bound_lipschitz
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E → F) (B : Set E) (hB : IsCompact B) (hConv : Convex ℝ B)
    (hS : ∀ y ∈ B, ContDiffAt ℝ (1+1) f y) :
    ∃ C : NNReal, (∀ y ∈ B, ‖f y‖ ≤ C) ∧ LipschitzOnWith C f B := by
  have hF : ContinuousOn (fun y => ‖f y‖) B :=
    fun y hy => ((hS y hy).continuousAt.norm).continuousWithinAt
  have hD : ContinuousOn (fun y => ‖fderiv ℝ f y‖) B :=
    fun y hy => ((hS y hy).fderiv_right_succ.continuousAt.norm).continuousWithinAt
  obtain ⟨a,ha⟩ := (hB.image_of_continuousOn hF).bddAbove
  obtain ⟨b,hb⟩ := (hB.image_of_continuousOn hD).bddAbove
  let C : NNReal := ⟨max 0 (max a b),le_max_left _ _⟩
  have hC₁ (y : E) (hy : y ∈ B) : ‖f y‖ ≤ (C:ℝ) :=
    (ha ⟨y,hy,rfl⟩).trans ((le_max_left _ _).trans (le_max_right ..))
  have hC₂ (y : E) (hy : y ∈ B) : ‖fderiv ℝ f y‖ ≤ (C:ℝ) :=
    (hb ⟨y,hy,rfl⟩).trans ((le_max_right _ _).trans (le_max_right ..))
  refine ⟨C,hC₁,?_⟩
  apply hConv.lipschitzOnWith_of_nnnorm_hasFDerivWithin_le
    (fun y hy => ((hS y hy).differentiableAt (by decide)).hasFDerivAt.hasFDerivWithinAt)
  intro y hy
  exact hC₂ y hy

end
end EMClassification
#print axioms EMClassification.horizon_local_compact_convex_C2_bound_lipschitz
