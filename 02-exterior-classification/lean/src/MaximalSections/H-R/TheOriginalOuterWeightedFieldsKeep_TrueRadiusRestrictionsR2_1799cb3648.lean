import C30RTod5OriginalThreeComponentMaxwellPricesCloseUnderTheirLiteralWeightedProductsAndCrossesR2
import TOD4_GRAPH_ACTUAL_OUTER_NATIVE_ANNULAR_LOG_TAIL_POWER_PAYMENTS

namespace EMClassification.Tod4
open Set Filter Function Metric
open Tod3.RestHarmonic Tod3.SpinClifford Tod3.PairedGeometry
open scoped Topology ContDiff BigOperators Matrix
noncomputable section
set_option autoImplicit false
local notation "E" => SpaceModel
local notation "SS" => C30RTod5TrueWeightedScalar
local notation "SV" => C30RTod5TrueWeightedVector
local notation "L" => c30rTod5OriginalPowerLogWeight

theorem c30rTod5_the_original_log_weight_zero_is_pure:L 0=actualOuterPureWeight:=
  funext (fun x=>pow_zero (actualOuterLogWeight x))

namespace C30RTod5TrueWeightedScalar

theorem restrict {S R:ℝ}{k j:ℕ}{f:E→ℝ}(a:SS S k j f)(h:S≤R):SS R k j f:=
  ⟨a.1.mono (fun _ hx=>h.trans_lt hx),a.2⟩

theorem fromPure {R:ℝ}{k:ℕ}{f:E→ℝ}
    (F:ContDiffOn ℝ ∞ f (restActualExteriorOpen R))
    (a:actualOuterAllCartesianWeightedRates f k actualOuterPureWeight):SS R k 0 f:=by
  refine ⟨F,?_⟩
  rw [c30rTod5_the_original_log_weight_zero_is_pure]
  exact a

theorem toPure {R:ℝ}{k:ℕ}{f:E→ℝ}(a:SS R k 0 f):
    actualOuterAllCartesianWeightedRates f k actualOuterPureWeight:=by
  rw [←c30rTod5_the_original_log_weight_zero_is_pure]
  exact a.2

theorem derivative {R:ℝ}{k j:ℕ}{f:E→ℝ}(a:SS R k j f)(i:Ix3):
    SS R (k+1) j (fun x=>normCutSpatialPartial f x i):=
  ⟨show ContDiffOn ℝ ∞ (actualGraphIteratedAxisDerivative [i] f) (restActualExteriorOpen R) from
      actualGraph_same_smooth_height_words_regular _ (rest_actual_exterior_isOpen R) f a.1 [i],
    actualOuter_same_all_cartesian_rate_derivative f k (L j) a.2 i⟩

theorem thenSmooth {R:ℝ}{f:E→ℝ}(F:SS R 0 0 f)(R1:1≤R)(a b:ℝ)(ap:0<a)(b0:0≤b)
    (inside:∀x:E,R<‖x‖→a≤f x ∧ f x≤b)
    (w:ℝ→ℝ)(ws:ContDiffOn ℝ ∞ w (Ioi (0:ℝ))):SS R 0 0 (fun x=>w (f x)):=by
  obtain ⟨sm,price⟩:=c30rTod5_every_same_real_optical_background_smooth_read_keeps_its_pure_zero_order_from_its_fixed_compact_values
    f w R a b R1 ap b0 F.1 F.toPure inside ws
  exact fromPure sm price

theorem inv {R:ℝ}{f:E→ℝ}(F:SS R 0 0 f)(R1:1≤R)(a b:ℝ)(ap:0<a)(b0:0≤b)
    (inside:∀x:E,R<‖x‖→a≤f x ∧ f x≤b):SS R 0 0 (fun x=>(f x)⁻¹):=
  F.thenSmooth R1 a b ap b0 inside (fun x=>x⁻¹) (contDiffOn_id.inv fun x hx=>(show 0<x from hx).ne')

theorem sqrt {R:ℝ}{f:E→ℝ}(F:SS R 0 0 f)(R1:1≤R)(a b:ℝ)(ap:0<a)(b0:0≤b)
    (inside:∀x:E,R<‖x‖→a≤f x ∧ f x≤b):SS R 0 0 (fun x=>Real.sqrt (f x)):=
  F.thenSmooth R1 a b ap b0 inside Real.sqrt (contDiffOn_id.sqrt fun x hx=>(show 0<x from hx).ne')

theorem tailSmall {R:ℝ}{k j:ℕ}{f:E→ℝ}(a:SS R (k+1) j f)
    (η:ℝ)(ηp:0<η):∃ T≥max R 1,∀ x:E,T<‖x‖→|f x|<η:=by
  obtain ⟨T,T1,A,A0,price⟩:=a.2 []
  obtain ⟨B,B0,logB,_⟩:=actualOuter_original_log_weight_has_sublinear_tail j
  let J:=max (max R 1) (max T (max 1 ((A*B/η+1)^2)))
  refine ⟨J,le_max_left _ _,fun x hx=>?_⟩
  have tj:T≤J:=(le_max_left _ _).trans (le_max_right _ _)
  have r1:1≤‖x‖:=((le_max_right _ _).trans (le_max_left _ _)).trans hx.le
  have rp:0<‖x‖:=zero_lt_one.trans_le r1
  have H:|f x|≤A*(1+Real.log ‖x‖)^j/‖x‖^(k+1):=by
    simpa only [restTrueCartesianIterated,List.length_nil,zero_add,c30rTod5OriginalPowerLogWeight,actualOuterLogWeight]
      using price x (tj.trans_lt hx)
  have l:=logB ‖x‖ r1
  have rpow:‖x‖^(1/6:ℝ)≤‖x‖^(1/2:ℝ):=Real.rpow_le_rpow_of_exponent_le r1 (by norm_num)
  have powr:‖x‖≤‖x‖^(k+1):=by
    simpa only [pow_one] using pow_le_pow_right₀ r1 (show 1≤k+1 by omega)
  have rad:(A*B/η+1)^2<‖x‖:=((le_max_right _ _).trans
    ((le_max_right _ _).trans (le_max_right _ _))).trans_lt hx
  have cb:0≤A*B/η:=div_nonneg (mul_nonneg A0 B0) ηp.le
  have cs:A*B/η<Real.sqrt ‖x‖:=by
    have t:0≤A*B/η+1:=by linarith only [cb]
    have h:=Real.sqrt_lt_sqrt (sq_nonneg (A*B/η+1)) rad
    rw [Real.sqrt_sq t] at h
    linarith only [h]
  have s0:0<Real.sqrt ‖x‖:=Real.sqrt_pos.mpr rp
  have d:A*B/Real.sqrt ‖x‖<η:=(div_lt_iff₀ s0).2 (by
    have t: A*B < Real.sqrt ‖x‖*η:=(div_lt_iff₀ ηp).1 cs
    simpa only [mul_comm] using t)
  calc
    |f x|≤A*(1+Real.log ‖x‖)^j/‖x‖^(k+1):=H
    _≤A*(B*Real.sqrt ‖x‖)/‖x‖^(k+1):=div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (l.trans (mul_le_mul_of_nonneg_left
        (by simpa only [Real.sqrt_eq_rpow] using rpow) B0)) A0) (pow_nonneg rp.le _)
    _≤A*(B*Real.sqrt ‖x‖)/‖x‖:=div_le_div_of_nonneg_left (by positivity) rp powr
    _=A*B/Real.sqrt ‖x‖:=by
      have ens:(Real.sqrt ‖x‖)^2=‖x‖:=Real.sq_sqrt rp.le
      calc
        _=A*(B*Real.sqrt ‖x‖)/(Real.sqrt ‖x‖)^2:=
          congrArg (fun t:ℝ=>A*(B*Real.sqrt ‖x‖)/t) ens.symm
        _=_:=by field_simp [s0.ne']
    _<η:=d

theorem tailBound {R:ℝ}{f:E→ℝ}(a:SS R 0 0 f):
    ∃ T≥max R 1,∃ B≥0,∀x:E,T<‖x‖→|f x|≤B:=by
  obtain ⟨T,T1,B,B0,price⟩:=a.toPure []
  refine ⟨max (max R 1) T,le_max_left _ _,B,B0,fun x hx=>?_⟩
  simpa only [restTrueCartesianIterated,List.length_nil,zero_add,actualOuterPureWeight,
    mul_one,pow_zero,div_one] using price x ((le_max_right _ _).trans_lt hx)
end C30RTod5TrueWeightedScalar

theorem c30rTod5_the_same_true_three_by_three_frame_multiplies_all_graded_original_vector_slots
    {R:ℝ}{k l i j:ℕ}(A:E→Matrix Ix3 Ix3 ℝ)(u:E→V3)
    (a:∀p q,SS R k i (fun x=>A x p q))(b:SV R l j u):
    SV R (k+l) (i+j) (fun x=>A x *ᵥ u x):=by
  intro p
  simpa only [Matrix.mulVec,dotProduct,Fin.sum_univ_three,add_assoc] using
    ((a p 0).mul (b 0)).add (((a p 1).mul (b 1)).add ((a p 2).mul (b 2)))

#print axioms C30RTod5TrueWeightedScalar.derivative
#print axioms C30RTod5TrueWeightedScalar.thenSmooth
#print axioms C30RTod5TrueWeightedScalar.tailSmall
#print axioms C30RTod5TrueWeightedScalar.tailBound
#print axioms c30rTod5_the_same_true_three_by_three_frame_multiplies_all_graded_original_vector_slots
end
end EMClassification.Tod4
