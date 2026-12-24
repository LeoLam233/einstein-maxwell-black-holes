import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod

open Set Filter MeasureTheory
open scoped Topology
namespace EMClassification

/-- The vertical line of the local volume flux ends at the true
height, retaining its weighted boundary value. The lower edge is off
the compact support of the vector field. -/
theorem nullFlux_vertical_line {l b : ℝ} (hl : l ≤ b)
    {W D : ℝ → ℝ} (hD : ∀ t ∈ uIcc l b, HasDerivAt W (D t) t)
    (hi : IntervalIntegrable D volume l b) (hW : W l = 0) :
    (∫ t in Ioo l b, D t) = W b := by
  rw [← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le hl,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hD hi,hW,sub_zero]

/-- The vertical term of the signed flux in a local graph box; the
only exceptional set is the usual product-integrable one. -/
theorem nullFlux_vertical_box {Y : Type*} [MeasurableSpace Y] (μ : Measure Y) [SFinite μ]
    {l : ℝ} {b : Y → ℝ} {W D : Y → ℝ → ℝ}
    (hbox : Integrable (fun p : Y × ℝ => (Ioo l (b p.1)).indicator (D p.1) p.2)
      (μ.prod volume))
    (h : ∀ᵐ x ∂μ, l ≤ b x ∧ (∀ t ∈ uIcc l (b x), HasDerivAt (W x) (D x t) t) ∧
      IntervalIntegrable (D x) volume l (b x) ∧ W x l = 0) :
    (∫ p : Y × ℝ, (Ioo l (b p.1)).indicator (D p.1) p.2 ∂μ.prod volume) =
      ∫ x, W x (b x) ∂μ := by
  rw [integral_prod _ hbox]
  apply integral_congr_ae
  filter_upwards [h] with x hx
  rw [integral_indicator measurableSet_Ioo]
  exact nullFlux_vertical_line hx.1 hx.2.1 hx.2.2.1 hx.2.2.2

end EMClassification

#print axioms EMClassification.nullFlux_vertical_line
#print axioms EMClassification.nullFlux_vertical_box
