import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import GEODESIC_ACTUAL_NORMAL_WORLD_R4

open Set Filter Function MeasureTheory
open scoped Topology
namespace EMClassification
noncomputable section

theorem horizon_actual_ac_scalar_derivative_zero
    (f : ℝ → ℝ) {a b : ℝ} (hab : a ≤ b)
    (hAC : AbsolutelyContinuousOnInterval f a b)
    (h0 : ∀ᵐ t ∂volume.restrict (Ioc a b), HasDerivAt f 0 t) :
    f b = f a := by
  have hI : (∫ t in a..b, deriv f t) = 0 := by
    rw [intervalIntegral.integral_of_le hab]
    calc
      (∫ t in Ioc a b, deriv f t) = ∫ _ in Ioc a b, (0:ℝ) :=
        integral_congr_ae (h0.mono fun _ h => h.deriv)
      _ = 0 := integral_zero _ _
  rw [hAC.integral_deriv_eq_sub] at hI
  exact sub_eq_zero.mp hI

/-- Coordinatewise scalar FTC yields equality of the same
physical four-vector; it does not appeal to a Banach-valued
FTC with unsupplied hypotheses. -/
theorem horizon_actual_normalized_log_ac_constant
    (f : ℝ → SpaceTimeModel) {a b : ℝ} (hab : a ≤ b)
    {K : NNReal} (hL : LipschitzOnWith K f (uIcc a b))
    (h0 : ∀ᵐ t ∂volume.restrict (Ioc a b), HasDerivAt f 0 t) :
    f b = f a := by
  apply PiLp.ext
  intro i
  let L : SpaceTimeModel →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 4 => ℝ) i
  have hLip := L.lipschitzWith.comp_lipschitzOnWith hL
  have hJet : ∀ᵐ t ∂volume.restrict (Ioc a b), HasDerivAt (L ∘ f) 0 t := by
    filter_upwards [h0] with t ht
    simpa only [map_zero] using L.hasFDerivAt.comp_hasDerivAt t ht
  exact horizon_actual_ac_scalar_derivative_zero (L ∘ f) hab hLip.absolutelyContinuousOnInterval hJet

end
end EMClassification
#print axioms EMClassification.horizon_actual_ac_scalar_derivative_zero
#print axioms EMClassification.horizon_actual_normalized_log_ac_constant
