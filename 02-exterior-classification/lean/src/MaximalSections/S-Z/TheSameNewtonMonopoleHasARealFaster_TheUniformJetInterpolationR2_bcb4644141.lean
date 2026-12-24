import TOD4_GRAPH_ACTUAL_OUTER_NATIVE_ANNULAR_LOG_TAIL_POWER_PAYMENTS
import integration_tod3.RestActualOuterHeightNewtonRate

namespace EMClassification.Tod4
open Set Filter Function Metric MeasureTheory
open Tod3.SpinWeak Tod3.RestNewton
open scoped Topology ContDiff ENNReal
noncomputable section
set_option autoImplicit false

/-- Absorb only a tenth, and keep the exact same filled tail and Newton
coefficient.  The strictly faster zeroth rate leaves room for the
pointwise-to-all-jets interpolation at exponent four thirds. -/
theorem c30rTod5_the_same_outer_Newton_coefficient_has_a_strictly_faster_zeroth_remainder_for_the_true_annular_interpolation
    (v:SpaceModel→ℝ)(S R B:ℝ)(R1:1≤R)(SR:S<R)(B0:0≤B)
    (vS:ContDiffOn ℝ ∞ v {x:SpaceModel|S<‖x‖})
    (vJ:RestActualExteriorFirstJetRate v (1/2:ℝ))
    (src:∀x:SpaceModel,2*R<‖x‖→
      |graphCoreLaplacian v x|≤B*((1+Real.log ‖x‖)^4*‖x‖^(-(7/2):ℝ))):
    let μ:=actualRestCriticalCoefficient (restOuterFilledTail R v)
    ∃K≥0,∀x:SpaceModel,2*R<‖x‖→|v x-μ*‖x‖⁻¹|≤K*‖x‖^(-(7/5):ℝ):=by
  intro μ
  obtain ⟨H,H0,log8,_⟩:=actualOuter_original_log_weight_has_sublinear_tail 8
  have log4(r:ℝ)(hr:1≤r):(1+Real.log r)^4≤Real.sqrt H*r^(1/10:ℝ):=by
    have rp:0<r:=zero_lt_one.trans_le hr
    have h:(1+Real.log r)^4≤Real.sqrt (H*r^(1/6:ℝ)):=
      Real.le_sqrt_of_sq_le (by rw [←pow_mul];exact log8 r hr)
    have e:Real.sqrt (r^(1/6:ℝ))=r^(1/12:ℝ):=by
      rw [Real.sqrt_eq_rpow,←Real.rpow_mul rp.le]
      norm_num
    rw [Real.sqrt_mul H0,e] at h
    exact h.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hr (by norm_num))
      (Real.sqrt_nonneg _))
  let t:ℝ:=17/5
  have t3:3<t:=by norm_num [t]
  have t4:t<4:=by norm_num [t]
  have srcStrong(x:SpaceModel)(hx:2*R<‖x‖):
      |graphCoreLaplacian v x|≤(B*Real.sqrt H)*‖x‖^(-t):=by
    have hr:1≤‖x‖:=by linarith only [R1,hx]
    have hp:0<‖x‖:=zero_lt_one.trans_le hr
    refine (src x hx).trans ?_
    calc
      _≤B*((Real.sqrt H*‖x‖^(1/10:ℝ))*‖x‖^(-(7/2):ℝ)):=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (log4 _ hr) (Real.rpow_nonneg hp.le _)) B0
      _ = _ := by
        rw [mul_assoc (Real.sqrt H),←Real.rpow_add hp,←mul_assoc,show (1/10:ℝ)+ -(7/2) = -t by norm_num [t]]
  let W:=restOuterFilledTail R v
  have R0:0<R:=zero_lt_one.trans_le R1
  have sm:ContDiff ℝ ∞ W:=rest_actual_outer_filled_tail_smooth S R R0 SR v vS
  obtain ⟨C,_,init⟩:=rest_actual_global_smooth_with_exterior_C1_defines_initial_jet W (1/2)
    (by norm_num) sm (rest_actual_filled_tail_has_same_exterior_first_rate R R0 v _ vJ)
  obtain ⟨A,A0,srcW⟩:=rest_actual_outer_filled_Laplacian_source_same_decay v S R t
    (B*Real.sqrt H) R1 SR (by norm_num [t]) (mul_nonneg B0 (Real.sqrt_nonneg _)) vS srcStrong
  have a0:0≤graphNewtonScale:=by unfold graphNewtonScale;positivity
  let V:ℝ:=(volume:Measure SpaceModel).real (closedBall 0 1)
  let D:=A*((2*graphNewtonScale)*(V+4*Real.pi/(4-t))+
     4*Real.pi*graphNewtonScale/(3-(1:ℝ))+8*Real.pi*graphNewtonScale/(t-3))
  have V0:0≤V:=ENNReal.toReal_nonneg
  have D0:0≤D:=by
    have pt:0<4-t:=sub_pos.mpr t4
    have pt':0<t-3:=sub_pos.mpr t3
    dsimp only [D]
    positivity
  let K:=D/(2:ℝ)^(-(7/5):ℝ)
  refine ⟨K,div_nonneg D0 (Real.rpow_nonneg (by norm_num) _),fun x hx=>?_⟩
  have r2:2≤‖x‖:=by linarith only [R1,hx]
  have rp:0<‖x‖:=by linarith only [r2]
  have price:=actual_rest_same_field_supercritical_first_jet W (1/2) C t A init t3 t4 A0 srcW x r2
  have pow:=actual_rest_supercritical_price_power 1 t graphNewtonScale (2*graphNewtonScale) A ‖x‖
    (by norm_num) (by norm_num) t3 t4 a0 (by positivity) A0 r2
  obtain ⟨read,_⟩:=rest_actual_filled_tail_same_zeroth_first R R0 v x hx
  change W x=v x at read
  have bound:=price.1.trans pow
  rw [read] at bound
  refine bound.trans_eq ?_
  change D*(‖x‖/2)^(3-(1:ℝ)-t)=K*‖x‖^(-(7/5):ℝ)
  rw [show (3:ℝ)-1-t= -(7/5) by norm_num [t],
    Real.div_rpow rp.le (by norm_num:(0:ℝ)≤2)]
  dsimp only [K]
  ring
#print axioms c30rTod5_the_same_outer_Newton_coefficient_has_a_strictly_faster_zeroth_remainder_for_the_true_annular_interpolation
end
end EMClassification.Tod4
