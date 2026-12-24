import C30RSeat03SharpSlots
import C30RSeat03SharpUnits

open Set Filter Function Metric Matrix
open scoped Topology Matrix BigOperators
namespace EMClassification.Tod4
open Tod3.StationaryTransform
noncomputable section

/-- The normalized array is exactly the physical (g_♯) metric with the constant
asymptotic unit changes. The D being raised to a real power is the squared
modulus of the original Einstein–Maxwell projective coefficient. -/
theorem c30r_normalized_family_is_exactly_original_horizontal_metric_in_its_true_units
    (s : ℝ) (g : R4) (U : ℂ) (hs : 0<s) (h1 : s≤1) :
    let w : C30RAFRankState := (s,(g 0 0+1,U))
    let lam := (1-s)/(1+s)
    let D := ‖(s:ℂ)+(1-(s:ℂ))*U‖^2
    let q := sharpQ lam (-(g 0 0))
    let Ap := D*(D/q)^(-(2/3):ℝ)
    0<c30rAFSharpD w → 0<c30rAFSharpQ w →
      ∀ i j, c30rAFNormalizedSharpMatrix s g U i j=
        (c30rAFSharpLengthUnit s*c30rAFSharpUnit s i)*(c30rAFSharpLengthUnit s*c30rAFSharpUnit s j)*
          horizontalSharpMetric g c30rAFTimeAxis lam Ap i j := by
  intro w lam D q Ap hD hQ i j
  have s1 : 0<1+s := by linarith only [hs]
  have s2 : 0<2*s := by positivity
  have expr : c30rAFSharpD w=D := by
    unfold c30rAFSharpD w D
    rw [Complex.sq_norm]
    simp only [Complex.normSq_apply,Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,
      Complex.ofReal_re,Complex.ofReal_im,Complex.one_re,Complex.one_im,Complex.mul_re,Complex.mul_im]
    ring
  have qexpr : c30rAFSharpQ w/(1+s)=q := by
    dsimp only [c30rAFSharpQ,w,q,sharpQ,lam];field_simp [s1.ne'] <;> ring
  have hqi : 0<c30rAFSharpQ w/(1+s) := div_pos hQ s1
  have rel := c30r_AF_sharp_density_is_original_relative_factor s g U hs hD hqi
  have simpI : s^2/(2*s/(1+s))=s*(1+s)/2 := by field_simp [s1.ne',hs.ne'] <;> ring
  let Ai := s^2*(s*(1+s)/2)^(-(2/3):ℝ)
  have Ai0 : 0<Ai := by dsimp only [Ai];positivity
  have paid : c30rAFSharpA w=Ap/Ai := by
    change c30rAFSharpA w=c30rAFSharpD w*(c30rAFSharpD w/(c30rAFSharpQ w/(1+s)))^(-(2/3):ℝ)/
      (s^2*(s^2/(2*s/(1+s)))^(-(2/3):ℝ)) at rel
    rwa [expr,qexpr,simpI] at rel
  have l : c30rAFSharpLengthUnit s^2*Ai=1 := (c30r_real_sharp_length_unit_is_actual_normalizer s hs h1).2.2
  have l2 : c30rAFSharpLengthUnit s*c30rAFSharpLengthUnit s=Ai⁻¹ := by
    apply (mul_left_inj' Ai0.ne').mp
    simpa only [←pow_two,inv_mul_cancel₀ Ai0.ne'] using l
  change c30rAFSharpUnit s i*c30rAFSharpUnit s j*(c30rAFSharpA w*
    horizontalSharpBase g c30rAFTimeAxis lam i j)=
      _*(Ap*horizontalSharpBase g c30rAFTimeAxis lam i j)
  rw [paid]
  calc
    _ = (c30rAFSharpUnit s i*c30rAFSharpUnit s j)*(Ap*horizontalSharpBase g c30rAFTimeAxis lam i j)*Ai⁻¹ := by ring
    _ = _ := by rw [←l2];ring

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30r_normalized_family_is_exactly_original_horizontal_metric_in_its_true_units
