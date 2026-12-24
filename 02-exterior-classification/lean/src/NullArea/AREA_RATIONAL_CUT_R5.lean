import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Basic.ENNReal.Real

open Set MeasureTheory
namespace EMClassification

variable {Y : Type*} [MeasurableSpace Y]

open Classical in
/-- Measurability of the endpoint reconstructed from the rational
positive-time tests of the actual ray. At an empty fiber it is zero
and the sup also allows an infinite endpoint. -/
noncomputable def rationalRayCut (A : ℚ → Set Y) (y : Y) : ENNReal :=
  ⨆ q : ℚ, if y ∈ A q then ENNReal.ofReal (q:ℝ) else 0

theorem measurable_rationalRayCut (A : ℚ → Set Y) (hA : ∀ q, MeasurableSet (A q)) :
    Measurable (rationalRayCut A) := by
  classical
  unfold rationalRayCut
  apply Measurable.iSup
  intro q
  exact measurable_const.piecewise (hA q) measurable_const

omit [MeasurableSpace Y] in
theorem rationalRayCut_empty (A : ℚ → Set Y) (y : Y) (hy : ∀ q, y ∉ A q) :
    rationalRayCut A y = 0 := by
  classical
  apply le_antisymm ?_ bot_le
  unfold rationalRayCut
  apply iSup_le
  intro q
  rw [ite_eq_right (hy q)]
  exact le_rfl

end EMClassification

#print axioms EMClassification.measurable_rationalRayCut
#print axioms EMClassification.rationalRayCut_empty
