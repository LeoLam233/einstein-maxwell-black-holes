import NULL_AREA_MOVING_LINE_FLUX_R2
import Mathlib.MeasureTheory.Integral.Prod

open Set Filter Function MeasureTheory
open scoped Topology ContDiff
namespace EMClassification
noncomputable section

/-- Fubini turns the real horizontal line identity into the box
identity for one horizontal coordinate. Y represents the other base
coordinates with their own restricted product volume. -/
theorem nullFlux_horizontal_box {Y : Type*} [MeasurableSpace Y]
    (μ : Measure Y) [SFinite μ]
    {a b l m n : ℝ} (hab : a ≤ b) (hlm : l ≤ m)
    {W : Y → ℝ × ℝ → ℝ} {D : Y → ℝ × ℝ → ℝ} {H : Y → ℝ → ℝ}
    (hin : Integrable (fun p : (Y × ℝ) × ℝ =>
      (Ioo l (H p.1.1 p.1.2)).indicator (fun u => D p.1.1 (p.1.2,u)) p.2)
      ((μ.prod (volume.restrict (Ioc a b))).prod volume))
    (hFiber : ∀ᵐ y ∂μ, ∃ K : NNReal,
      ContDiff ℝ 1 (W y) ∧ LipschitzOnWith K (H y) (Icc a b) ∧
      MapsTo (H y) (Icc a b) (Icc m n) ∧
      movingBoxPrimitive (W y) l (a,H y a) = 0 ∧
      movingBoxPrimitive (W y) l (b,H y b) = 0 ∧
      IntegrableOn (fun x => deriv (H y) x * W y (x,H y x)) (Ioc a b) ∧
      IntegrableOn (fun x => ∫ u in l..H y x, fderiv ℝ (W y) (x,u) (1,0)) (Ioc a b) ∧
      (∀ x u, D y (x,u) = fderiv ℝ (W y) (x,u) (1,0))) :
    (∫ p : (Y × ℝ) × ℝ,
      (Ioo l (H p.1.1 p.1.2)).indicator (fun u => D p.1.1 (p.1.2,u)) p.2
        ∂(μ.prod (volume.restrict (Ioc a b))).prod volume) =
      -(∫ y, (∫ x in Ioc a b, deriv (H y) x * W y (x,H y x)) ∂μ) := by
  rw [integral_prod _ hin,integral_prod _ hin.integral_prod_left,← integral_neg]
  apply integral_congr_ae
  filter_upwards [hFiber] with y hy
  obtain ⟨K,hW,hLip,hRange,hLo,hHi,hB,hJ,hD⟩ := hy
  rw [← movingBoxPrimitive_horizontal_flux hW hab hLip hRange hLo hHi hB hJ]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  rw [integral_indicator measurableSet_Ioo,← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (hlm.trans (hRange ⟨hx.1.le,hx.2⟩).1)]
  simp_rw [hD]

end
end EMClassification
#print axioms EMClassification.nullFlux_horizontal_box
