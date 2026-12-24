import NULL_AREA_AREA_FORMULA_R3
import Mathlib.MeasureTheory.Integral.Bochner.Set

open Set Filter Function MeasureTheory
namespace EMClassification

/-- Glue the signed change-of-variables identities across disjoint
inverse branches. Transporting the absolute values first establishes
integrability on the entire source, not only convergence branchwise. -/
theorem rayFlux_countable_signed_transport {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) (D : ℕ → Set X) (C : ℕ → Set Y)
    (hD : ∀ n, MeasurableSet (D n)) (hC : ∀ n, MeasurableSet (C n))
    (hdD : Pairwise (Disjoint on D)) (hdC : Pairwise (Disjoint on C))
    (w : X → ℝ) (v : Y → ℝ) (hV : IntegrableOn v (⋃ n, C n) ν)
    (hW : ∀ n, IntegrableOn w (D n) μ)
    (hAbs : ∀ n, (∫ x in D n, ‖w x‖ ∂μ) = ∫ y in C n, ‖v y‖ ∂ν)
    (hSign : ∀ n, (∫ x in D n, w x ∂μ) = ∫ y in C n, v y ∂ν) :
    IntegrableOn w (⋃ n, D n) μ ∧
      (∫ x in ⋃ n, D n, w x ∂μ) = ∫ y in ⋃ n, C n, v y ∂ν := by
  have hsum := (hasSum_integral_iUnion hC hdC hV.norm).summable
  have hsum' : Summable (fun n => ∫ x in D n, ‖w x‖ ∂μ) := by
    simpa only [hAbs] using hsum
  have hw := integrableOn_iUnion_of_summable_integral_norm hW hsum'
  refine ⟨hw,?_⟩
  rw [integral_iUnion hD hdD hw,integral_iUnion hC hdC hV]
  exact tsum_congr hSign

end EMClassification
#print axioms EMClassification.rayFlux_countable_signed_transport
