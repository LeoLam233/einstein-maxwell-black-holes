import C30RTod5OriginalThreeComponentMaxwellPricesCloseUnderTheirLiteralWeightedProductsAndCrossesR2
import C30RTod5TheTrueSquaredCartesianRadiusPreservesGradedNativeWordRatesWithoutDroppingLogWeightsR2

namespace EMClassification.Tod4
open Set Filter Function Metric
open Tod3.RestHarmonic Tod3.SpinClifford
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false
local notation "E" => SpaceModel
local notation "WS" => C30RTod5TrueWeightedScalar

theorem c30rTod5_the_true_unit_reciprocal_harmonic_radius_has_its_full_pure_first_graded_order
    (R:ℝ)(R1:1≤R):WS R 1 0 (fun x:E=>(‖x‖)⁻¹):=by
  let q:=restActualPureMonopole 1
  have hs:ContDiffOn ℝ ∞ q (restActualExteriorOpen R):=by
    intro x hx
    have far:R<‖x‖:=hx
    exact (rest_actual_pole_smooth_on_nonzero 1 x
      (norm_pos_iff.mp (zero_lt_one.trans (R1.trans_lt far)))).contDiffWithinAt
  have h:WS R 1 0 q:=by
    refine ⟨hs,?_⟩
    rw [show c30rTod5OriginalPowerLogWeight 0=actualOuterPureWeight from
      funext (fun x=>pow_zero (actualOuterLogWeight x))]
    exact actualOuter_same_pole_has_pure_all_word_rate 1
  exact h.congr (fun x _=>show (1:ℝ)*(‖x‖)⁻¹=‖x‖⁻¹ by rw [one_mul])

theorem c30rTod5_multiplying_by_the_same_true_original_harmonic_radius_removes_exactly_one_weighted_grade
    {R:ℝ}(R1:1≤R){k j:ℕ}{f:E→ℝ}(h:WS R (k+1) j f):
    WS R k j (fun x=>‖x‖*f x):=by
  let O:=restActualExteriorOpen R
  let q:=fun x:E=>(‖x‖)⁻¹
  let a:=fun x=>q x*f x
  let b:=fun x=>‖x‖^2*a x
  have ha:WS R (k+2) j a:=by
    have hh:=(c30rTod5_the_true_unit_reciprocal_harmonic_radius_has_its_full_pure_first_graded_order R R1).mul h
    simpa only [show 1+(k+1)=k+2 by omega,zero_add] using hh
  have rad:ContDiff ℝ ∞ (fun x:E=>‖x‖^2):=by
    rw [show (fun x:E=>‖x‖^2)=(fun x=>∑i:Ix3,(x i)^2) from funext EuclideanSpace.real_norm_sq_eq]
    refine contDiffOn_univ.mp (ContDiffOn.sum (fun i _=>?_))
    let A:E→L[ℝ]ℝ:=EuclideanSpace.proj i
    exact (A.contDiff.pow 2).contDiffOn
  have hb:WS R k j b:=
    ⟨rad.contDiffOn.mul ha.1,c30rTod5_the_literal_squared_radius_removes_two_graded_orders_without_losing_the_true_cartesian_weight
      a _ R k ha.1 ha.2⟩
  refine hb.congr (fun x hx=>?_ )
  have rr:R<‖x‖:=hx
  have r0:0<‖x‖:=zero_lt_one.trans (R1.trans_lt rr)
  change ‖x‖^2*(‖x‖⁻¹*f x)=‖x‖*f x
  calc
    _=‖x‖*((‖x‖*‖x‖⁻¹)*f x):=by ring
    _=_:=by rw [mul_inv_cancel₀ r0.ne',one_mul]

#print axioms c30rTod5_the_true_unit_reciprocal_harmonic_radius_has_its_full_pure_first_graded_order
#print axioms c30rTod5_multiplying_by_the_same_true_original_harmonic_radius_removes_exactly_one_weighted_grade
end
end EMClassification.Tod4
