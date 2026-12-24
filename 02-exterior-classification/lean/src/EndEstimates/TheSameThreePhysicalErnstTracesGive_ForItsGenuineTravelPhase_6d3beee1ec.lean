import C30RTod6TheActualScaledMetricOnTheGenuinePositiveShoulderPricesTheTimeLegOfItsOwnCompensatedPhysicalChartAndNoSeparateRawComparisonIsRequired
import C30RSeatEndsTheActualThreeCanonicalPotentialTracesAndTheSamePhysicalAngularScreenProduceTheSmoothPositiveParameterizedInnerCapAndReturnTheUnchangedCapAtOneR3
namespace EMClassification.C30RSeatEnds
open Set
noncomputable section
set_option autoImplicit false

/-- On the whole closed interval the lower bound is independent of the
three Ernst readings and the size of the nonnegative stationary screen
entry.  It follows from the very same positive canonical factor, by cubing. -/
theorem c30rTod6_the_actual_three_original_Ernst_traces_yield_a_universal_lower_normal_clock_on_every_positive_end_throughout_the_entire_closed_parameter_interval
 (s q a b w:ℝ)(hs:s∈Icc (0:ℝ) 1)(hq:0≤q):
 let v:=1+actualAngularCapJitter s*q
 let d:=actualAngularCapCanonicalD s q a b w
 let h:=actualAngularCapCanonicalFactor s q a b w
 1≤v ∧ 1/4≤d ∧ h^3=d*v^2 ∧ 1/2≤h:=by
 intro v d h
 let U:=(1+q+a^2+b^2)/2
 have hb:1/2≤U:=by dsimp [U];linarith only [hq,sq_nonneg a,sq_nonneg b]
 have first:1/2≤U+s*(1-U):=by nlinarith only [mul_nonneg (sub_nonneg.mpr hs.2) (sub_nonneg.mpr hb),hs.1]
 have dLow:(1/4:ℝ)≤d:=by
   change 1/4≤(U+s*(1-U))^2+((s-1)*w/2)^2
   nlinarith only [first,sq_nonneg (U+s*(1-U)-1/2),sq_nonneg ((s-1)*w/2)]
 have jitter:0≤actualAngularCapJitter s:=div_nonneg (sub_nonneg.mpr hs.2) (by linarith only [hs.1])
 have vLow:1≤v:=by dsimp [v];linarith only [mul_nonneg jitter hq]
 have dp:0<d:=lt_of_lt_of_le (by norm_num) dLow
 have vp:0<v:=lt_of_lt_of_le (by norm_num) vLow
 have rat:0<d/v:=div_pos dp vp
 have hp:0<h:=mul_pos (Real.rpow_pos_of_pos rat _) dp
 have third:((d/v)^(-(2:ℝ)/3))^(3:ℕ)=((d/v)^2)⁻¹:=by
   calc ((d/v)^(-(2:ℝ)/3))^(3:ℕ)=((d/v)^(-(2:ℝ)/3))^(3:ℝ):=by norm_num
        _=(d/v)^((-(2:ℝ)/3)*3):=(Real.rpow_mul rat.le _ _).symm
        _=((d/v)^2)⁻¹:=by rw [show (-(2:ℝ)/3)*3= -(2:ℝ) by norm_num,Real.rpow_neg rat.le];norm_num
 have cube:h^3=d*v^2:=by
   change (((d/v)^(-(2:ℝ)/3))*d)^3=_
   rw [mul_pow,third]
   field_simp [dp.ne',vp.ne'] <;> ring
 refine ⟨vLow,dLow,cube,?_⟩
 by_contra! bad
 have v2:1≤v^2:=by nlinarith only [vLow,sq_nonneg (v-1)]
 have lb:=mul_le_mul_of_nonneg_left v2 dp.le
 have fac:0<h^2+h/2+(1:ℝ)/4:=by positivity
 nlinarith only [cube,dLow,lb,mul_pos (sub_pos.mpr bad) fac]

/-- The same real time-minus-rotation phase can be used on both sides of
a cut with a single margin controlled only by κ and the measured jet price. -/
theorem c30rTod6_one_uniform_actual_negative_price_on_both_positive_shoulders_follows_from_their_physical_jet_price_and_three_original_Ernst_readings
 (κ C:ℝ)(kp:0<κ)(cp:0≤C):
 ∃δ>0,∀ε∈Ioo (0:ℝ) δ,∀s∈Icc (0:ℝ) 1,∀q≥(0:ℝ),∀a b w r:ℝ,r∈Icc (1/2:ℝ) 1→∀v:ℝ,
 |ε⁻¹^2*v+actualAngularCapCanonicalFactor s q a b w*(κ*r)^2|≤C*ε→ε⁻¹^2*v≤ -(κ^2/16) ∧ v<0:=by
 obtain ⟨δ,dp,floor⟩:=c30rTod6_the_compensated_physical_phase_on_the_same_positive_end_is_strictly_timelike_at_all_sufficiently_late_scales_with_its_original_uniform_margin κ (1/2) C kp (by norm_num) cp
 refine ⟨δ,dp,?_⟩
 intro ε ep s hs q hq a b w r hr v err
 have hl:1/2≤actualAngularCapCanonicalFactor s q a b w:=
   (c30rTod6_the_actual_three_original_Ernst_traces_yield_a_universal_lower_normal_clock_on_every_positive_end_throughout_the_entire_closed_parameter_interval s q a b w hs hq).2.2.2
 obtain ⟨f,n⟩:=floor ε ep _ hl r hr v err
 exact ⟨f.trans_eq (by ring),n⟩
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.c30rTod6_the_actual_three_original_Ernst_traces_yield_a_universal_lower_normal_clock_on_every_positive_end_throughout_the_entire_closed_parameter_interval
#print axioms EMClassification.C30RSeatEnds.c30rTod6_one_uniform_actual_negative_price_on_both_positive_shoulders_follows_from_their_physical_jet_price_and_three_original_Ernst_readings
