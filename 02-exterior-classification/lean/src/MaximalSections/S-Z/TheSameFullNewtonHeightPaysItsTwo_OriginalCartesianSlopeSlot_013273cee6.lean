import C30RTod5TheSameActualAffineAnnularWordsReturnEveryPhysicalFrechetRateWithoutChangingTheHeightOrItsPoleR2
import TOD4_GRAPH_ACTUAL_REST_CARTESIAN_GRADED_SUM_AND_RATE_WEAKENING_R3

namespace EMClassification.Tod4
open Set Filter Function Metric
open Tod3.SpinClifford Tod3.SpinWeak Tod3.RestHarmonic
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false
local notation "V" => SpaceModel

/-- The exact Newton remainder at order four thirds retains the
standard integer order one of the full height. Its real three derivative
slots therefore have integer order two at every higher order. -/
theorem c30rTod5_the_same_Newton_height_uses_its_original_full_graded_cartesian_height_and_each_slope_order
    (v:V→ℝ)(μ S:ℝ)(S1:1≤S)(vs:ContDiffOn ℝ ∞ v (restActualExteriorOpen S))
    (rem:∀n:ℕ,∃T≥1,∃C≥0,∀x:V,T<‖x‖→
      ‖iteratedFDeriv ℝ n (fun y=>v y-restActualPureMonopole μ y) x‖≤C*‖x‖^(-(4/3:ℝ)-(n:ℝ))):
    actualOuterAllCartesianWeightedRates v 1 actualOuterPureWeight ∧
      ∀i:Ix3,actualOuterAllCartesianWeightedRates (graphDir (endUnitAxis i) v) 2 actualOuterPureWeight:=by
  let W:=restActualExteriorOpen S
  let P:=restActualPureMonopole μ
  let E:=fun x=>v x-P x
  have Wo:IsOpen W:=isOpen_lt continuous_const continuous_norm
  have PS:ContDiffOn ℝ ∞ P W:=by
    intro x hx
    have hh:S<‖x‖:=hx
    exact (rest_actual_pole_smooth_on_nonzero μ x
      (norm_pos_iff.mp (zero_lt_one.trans (S1.trans_lt hh)))).contDiffWithinAt
  have ES:ContDiffOn ℝ ∞ E W:=vs.sub PS
  have ER:actualOuterAllCartesianWeightedRates E 1 actualOuterPureWeight:=by
    intro I
    obtain ⟨T,T1,C,C0,Q⟩:=rem I.length
    refine ⟨max T S,T1.trans (le_max_left _ _),C,C0,fun x hx=>?_⟩
    have R1:1≤‖x‖:=T1.trans ((le_max_left _ _).trans hx.le)
    have rp:0<‖x‖:=zero_lt_one.trans_le R1
    have wx:x∈W:=(le_max_right _ _).trans_lt hx
    rw [actualOuter_rest_original_cartesian_words_are_same_words]
    refine ((c30rTod5_each_actual_cartesian_axis_word_is_bounded_by_its_true_frechet_jet W Wo E ES x wx I).trans
      (Q x ((le_max_left _ _).trans_lt hx))).trans ?_
    have ex:-(4/3:ℝ)-(I.length:ℝ) ≤ -((I.length+1:ℕ):ℝ):=by
      push_cast
      linarith
    have pow:‖x‖^(-((I.length+1:ℕ):ℝ))=(‖x‖^(I.length+1))⁻¹:=by
      rw [Real.rpow_neg rp.le,Real.rpow_natCast]
    exact (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le R1 ex) C0).trans_eq (by
      rw [pow];simp only [actualOuterPureWeight,mul_one,div_eq_mul_inv])
  have PR:actualOuterAllCartesianWeightedRates P 1 actualOuterPureWeight:=
    actualOuter_same_pole_has_pure_all_word_rate μ
  have paid:actualOuterAllCartesianWeightedRates (fun x=>E x+P x) 1 actualOuterPureWeight:=
    actualOuter_same_weighted_word_rate_add_on_end S E P 1 actualOuterPureWeight ES PS ER PR
  have h:actualOuterAllCartesianWeightedRates v 1 actualOuterPureWeight:=
    actualOuter_same_weighted_word_rate_congr_on_end S (fun x=>E x+P x) v 1 actualOuterPureWeight
      (fun x _=>sub_add_cancel _ _) paid
  exact ⟨h,fun i=>actualOuter_same_all_cartesian_rate_derivative v 1 actualOuterPureWeight h i⟩

#print axioms c30rTod5_the_same_Newton_height_uses_its_original_full_graded_cartesian_height_and_each_slope_order
end
end EMClassification.Tod4
