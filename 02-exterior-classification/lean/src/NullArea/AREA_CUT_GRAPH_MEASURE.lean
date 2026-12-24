import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

open Set MeasureTheory
namespace EMClassification

variable {Y : Type*} [MeasurableSpace Y]

/-- Finite endpoint parameters form a null graph in the actual product
of sphere area and Lebesgue affine time. This only uses measurability
of the endpoint parameter, not continuity or a spacetime endpoint. -/
theorem rayCut_graph_measure_zero (μ : Measure Y) [SFinite μ]
    (c : Y → ℝ) (hc : Measurable c) :
    (μ.prod volume) {p : Y × ℝ | p.2 = c p.1} = 0 := by
  have hset : MeasurableSet {p : Y × ℝ | p.2 = c p.1} :=
    measurableSet_eq_fun measurable_snd (hc.comp measurable_fst)
  rw [Measure.prod_apply hset]
  have he (y : Y) : (Prod.mk y) ⁻¹' {p : Y × ℝ | p.2 = c p.1} = {c y} := by
    ext t
    rfl
  simp only [he,Real.volume_singleton,lintegral_zero]

end EMClassification

#print axioms EMClassification.rayCut_graph_measure_zero
