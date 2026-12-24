import TOD4_GRAPH_MEAN_ZERO_LAX_MILGRAM_R6
import TOD4_GRAPH_WEAK_COMPLETION_R2
import TOD4_GRAPH_POINCARE_FROM_ACTUAL_COMPACTNESS_R2
import TOD4_GRAPH_L2_VARIABLE_COEFFICIENT_R3

/-! One variational inverse in the actual scalar/gradient Hilbert
completion, using the actual variable elliptic coefficient and
one physical volume. The compact chart approximants and zero
mean-gradient kernel are exact upstream obligations. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory
open scoped Topology
noncomputable section

variable {X F : Type*} [MeasurableSpace X]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

theorem actualClosedStationaryGraph_weak_inverse_same_density
    (μ : Measure X)
    (D : Submodule ℝ (StationaryGraphHilbertPair (Lp ℝ 2 μ) (Lp F 2 μ)))
    (A : X→F→L[ℝ] F) (hA : AEStronglyMeasurable A μ)
    (C κ : ℝ) (C₀ : 0≤C) (κ₀ : 0<κ)
    (hC : ∀ᵐ x ∂μ, ‖A x‖≤C)
    (hEll : ∀ᵐ x ∂μ, ∀ v : F, κ*‖v‖^2 ≤ inner ℝ (A x v) v)
    (hKernel : ∀ u : StationaryGraphCompleted D,stationaryGraphCompleteGradient D u=0 → u=0)
    (hApprox : ∀ δ>0,∃ K : Submodule ℝ (Lp ℝ 2 μ),∃ _ : FiniteDimensional ℝ K,
      ∀ u : StationaryGraphCompleted D,‖u‖≤1→∃ v : K,‖stationaryGraphCompleteScalar D u-(v:Lp ℝ 2 μ)‖≤δ)
    (f : Lp ℝ 2 μ) :
    ∃ P>0,∃! u : StationaryGraphCompleted D,
      (∀ v : StationaryGraphCompleted D,
        (∫ x, inner ℝ (A x (stationaryGraphCompleteGradient D u x))
          (stationaryGraphCompleteGradient D v x) ∂μ) =
          -(∫ x, inner ℝ (f x) (stationaryGraphCompleteScalar D v x) ∂μ)) ∧
      ‖u‖≤(P^2/κ)*‖(innerSL ℝ f).comp (stationaryGraphCompleteScalar D)‖ := by
  let d := stationaryGraphCompleteGradient D
  let l := stationaryGraphCompleteScalar D
  let Ac := stationaryGraphL2Coefficient μ A hA C C₀ hC
  let ℓ := -((innerSL ℝ f).comp l)
  obtain ⟨P,hP,hPoincare⟩ := stationaryGraph_meanZero_Poincare_of_closed_graph l d
    (stationaryGraph_complete_norm D) (stationaryGraphComplete_actual_graph_closed D) hKernel hApprox
  have hEll' (v : Lp F 2 μ) : κ*‖v‖^2 ≤ inner ℝ (Ac v) v :=
    stationaryGraphL2Coefficient_elliptic μ A hA C κ C₀ hC hEll v
  obtain ⟨u,hu,hUnique⟩ := stationaryGraph_meanZero_weak_inverse d Ac P κ hP κ₀ hPoincare hEll' ℓ
  have hAc (v w : StationaryGraphCompleted D) :
      inner ℝ (Ac (d v)) (d w) = ∫ x, inner ℝ (A x (d v x)) (d w x) ∂μ := by
    rw [MeasureTheory.L2.inner_def]
    apply integral_congr_ae
    filter_upwards [stationaryGraphL2Coefficient_ae_read μ A hA C C₀ hC (d v)] with x hx
    rw [hx]
  have hLoad (v : StationaryGraphCompleted D) :
      ℓ v = -(∫ x,inner ℝ (f x) (l v x) ∂μ) := by
    change -inner ℝ f (l v) = _
    rw [MeasureTheory.L2.inner_def]
  have hBudget : ‖ℓ‖ = ‖(innerSL ℝ f).comp l‖ := by
    change ‖-((innerSL ℝ f).comp l)‖=‖(innerSL ℝ f).comp l‖
    exact norm_neg ((innerSL ℝ f).comp l)
  refine ⟨P,hP,u,⟨fun v=>?_,?_⟩,?_⟩
  · rw [←hAc u v, ←hLoad v]
    exact hu.1 v
  · exact (hBudget.symm ▸ hu.2)
  · intro w hw
    apply hUnique
    constructor
    · intro v
      rw [hAc w v,hLoad v]
      exact hw.1 v
    · exact hBudget ▸ hw.2

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualClosedStationaryGraph_weak_inverse_same_density