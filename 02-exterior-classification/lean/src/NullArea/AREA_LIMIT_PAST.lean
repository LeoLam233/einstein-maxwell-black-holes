import Mathlib.MeasureTheory.Integral.Bochner.Set

open Set Filter MeasureTheory
open scoped Topology
namespace EMClassification

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- Pass the finite null-area cap to the stationary limiting past by
dominated convergence in the ambient volume integral, with no choice
of limiting cut parameters or subset of generators. -/
theorem nullFlux_limit_past (P : ℕ → Set X) (hP : ∀ n, MeasurableSet (P n))
    (hm : Monotone P) (w : X → ℝ) {C : ℝ}
    (hi : IntegrableOn w (⋃ n, P n) μ)
    (hbound : ∀ n, (∫ x in P n, w x ∂μ) ∈ Icc (0:ℝ) C) :
    (∫ x in ⋃ n, P n, w x ∂μ) ∈ Icc (0:ℝ) C :=
  isClosed_Icc.mem_of_tendsto (tendsto_setIntegral_of_monotone hP hm hi)
    (Eventually.of_forall hbound)

end EMClassification
#print axioms EMClassification.nullFlux_limit_past
