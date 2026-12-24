import TOD6_HORIZON_MOSER_ITERATION_UNIFORM_BOUND
import Mathlib.Analysis.SpecialFunctions.Pow.Real

open Set Function MeasureTheory Metric
namespace EMClassification
noncomputable section

def horizonMoserRadius (q : ℝ) (j : ℕ) : ℝ := q*(1/2+((2:ℝ)^(j+2))⁻¹)

theorem horizon_moser_radius_geometry {q : ℝ} (hq : 0 < q) :
    horizonMoserRadius q 0 = 3*q/4 ∧
    ∀ j,
      q/2 < horizonMoserRadius q j ∧
      horizonMoserRadius q (j+1) < horizonMoserRadius q j ∧
      horizonMoserRadius q j - horizonMoserRadius q (j+1) = q*horizonMoserGap j := by
  refine ⟨by unfold horizonMoserRadius; norm_num; ring,?_⟩
  intro j
  have hQ : 0 < ((2:ℝ)^(j+2))⁻¹ := by positivity
  have hGap : horizonMoserRadius q j - horizonMoserRadius q (j+1) = q*horizonMoserGap j := by
    unfold horizonMoserRadius horizonMoserGap
    rw [show j+1+2 = j+3 by omega,show j+3 = (j+2)+1 by omega,pow_succ (2:ℝ) (j+2),mul_inv]
    ring
  have hPos : 0 < q*horizonMoserGap j := by unfold horizonMoserGap; positivity
  refine ⟨?_,sub_pos.mp (hGap.symm ▸ hPos),hGap⟩
  unfold horizonMoserRadius
  nlinarith only [mul_pos hq hQ]

theorem horizon_moser_radius_price_scale {q C : ℝ} (hq : 0 < q) (j : ℕ) :
    C*(horizonMoserP j)^4/
      (horizonMoserRadius q j-horizonMoserRadius q (j+1))^2 =
    (C/q^2)*(horizonMoserP j)^4/(horizonMoserGap j)^2 := by
  rw [((horizon_moser_radius_geometry hq).2 j).2.2,mul_pow]
  ring

end
end EMClassification
#print axioms EMClassification.horizon_moser_radius_geometry
#print axioms EMClassification.horizon_moser_radius_price_scale