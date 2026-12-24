import C30RTod5TheTrueSquaredCartesianRadiusPreservesGradedNativeWordRatesWithoutDroppingLogWeightsR2
import C30RTod5ARealPositiveBackgroundCoefficientRetainsItsPureJetsAndItsFixedPhysicalLogWeightsR2

namespace EMClassification.Tod4
open Set Filter Function Metric ContinuousLinearMap
open Tod3.RestHarmonic Tod3.SpinClifford Tod3.SpinWeak
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
local notation "V" => SpaceModel
local notation "LL" => c30rTod5TruePhysicalLogSquareWeight
local notation "L" => actualOuterLogWeight
local notation "P" => actualOuterPureWeight

def c30rTod5OpticalMassCylinderRatio (u v f:V→ℝ)(x:V):ℝ:=
  ‖x‖^2*(u x^2+v x^2)/f x

theorem c30rTod5_the_literal_complex_Ernst_mass_monopole_owns_the_full_graded_normalized_optical_radius
    (u v f:V→ℝ)(μ S C:ℝ)(S1:1≤S)(C0:0≤C)
    (us:ContDiffOn ℝ ∞ u (restActualExteriorOpen S))
    (vs:ContDiffOn ℝ ∞ v (restActualExteriorOpen S))
    (fs:ContDiffOn ℝ ∞ f (restActualExteriorOpen S))
    (fbox:∀x:V,S<‖x‖→(1/2:ℝ)≤f x ∧ f x≤C)
    (ur:actualOuterAllCartesianWeightedRates (fun x=>u x-restActualPureMonopole μ x) 2 L)
    (vr:actualOuterAllCartesianWeightedRates v 2 L)
    (fr:actualOuterAllCartesianWeightedRates (fun x=>1-f x) 1 P):
    let χ:=c30rTod5OpticalMassCylinderRatio u v f
    ContDiffOn ℝ ∞ χ (restActualExteriorOpen S) ∧
      actualOuterAllCartesianWeightedRates χ 0 P ∧
      actualOuterAllCartesianWeightedRates (fun x=>χ x-μ^2) 1 LL:=by
  intro χ
  let O:=restActualExteriorOpen S
  let q:=restActualPureMonopole 1
  let p:=restActualPureMonopole μ
  let a:=fun x=>u x-p x
  let b:=fun x=>u x+p x
  have pole(c:ℝ):ContDiffOn ℝ ∞ (restActualPureMonopole c) O:=by
    intro x hx
    have far:S<‖x‖:=hx
    exact (rest_actual_pole_smooth_on_nonzero c x
      (norm_pos_iff.mp (zero_lt_one.trans (S1.trans_lt far)))).contDiffWithinAt
  have qS:ContDiffOn ℝ ∞ q O:=pole 1
  have aS:ContDiffOn ℝ ∞ a O:=us.sub (pole μ)
  have bS:ContDiffOn ℝ ∞ b O:=us.add (pole μ)
  have ap:actualOuterAllCartesianWeightedRates a 1 P:=actualOuter_same_log_weight_can_pay_previous_pure_order _ 1 ur
  have rawu:actualOuterAllCartesianWeightedRates u 1 P:=
    actualOuter_same_weighted_word_rate_congr_on_end S (fun x=>a x+p x) u 1 P
      (fun x _=>sub_add_cancel _ _) (actualOuter_same_weighted_word_rate_add_on_end S a p 1 P
        aS (pole μ) ap (actualOuter_same_pole_has_pure_all_word_rate μ))
  have bp:actualOuterAllCartesianWeightedRates b 1 P:=actualOuter_same_weighted_word_rate_add_on_end S u p 1 P
    us (pole μ) rawu (actualOuter_same_pole_has_pure_all_word_rate μ)
  have f0:actualOuterAllCartesianWeightedRates f 0 P:=by
    refine actualOuter_same_weighted_word_rate_congr_on_end S (fun x=>1+(-1)*(1-f x)) f 0 P
      (fun x _=>by ring) (actualOuter_same_weighted_word_rate_add_on_end S (fun _=>1) (fun x=>(-1)*(1-f x))
        0 P contDiffOn_const (contDiffOn_const.mul (contDiffOn_const.sub fs))
        (actualOuter_same_constant_has_pure_order_zero 1) ?_)
    exact actualOuter_same_pure_word_rates_multiply S (fun _=> -1) (fun x=>1-f x) 0 0
      contDiffOn_const (contDiffOn_const.sub fs) (actualOuter_same_constant_has_pure_order_zero (-1))
      (actualOuter_same_pure_weight_can_weaken_order _ 0 1 (by norm_num) fr)
  obtain ⟨fiS,fi⟩:=c30rTod5_every_same_real_optical_background_smooth_read_keeps_its_pure_zero_order_from_its_fixed_compact_values
    f (fun t=>1/t) S (1/2) C S1 (by norm_num) C0 fs f0 fbox
    (contDiffOn_const.div contDiffOn_id (fun x h=>(show 0<x from h).ne'))
  let G:=fun x=> a x*b x+v x*v x+(μ^2)*(1-f x)*(q x*q x)
  have gS:ContDiffOn ℝ ∞ G O:=
    ((aS.mul bS).add (vs.mul vs)).add ((contDiffOn_const.mul (contDiffOn_const.sub fs)).mul (qS.mul qS))
  have logpos(x:V)(h:1≤‖x‖):1≤L x:=le_add_of_nonneg_right (Real.log_nonneg h)
  have WW(x:V)(h:1≤‖x‖):L x≤LL x:=by
    unfold c30rTod5TruePhysicalLogSquareWeight
    exact (pow_one (L x)).symm.trans_le (pow_le_pow_right₀ (logpos x h) (by norm_num))
  have LL0(x:V)(_h:1≤‖x‖):0≤LL x:=sq_nonneg _
  have LP(x:V)(h:1≤‖x‖):P x≤LL x:=(logpos x h).trans (WW x h)
  have d₁:actualOuterAllCartesianWeightedRates (fun x=>a x*b x) 3 LL:=
    c30rTod5_the_true_weighted_word_limit_can_change_to_a_larger_fixed_native_weight _ L LL 3
      (by simpa only [actualOuterPureWeight,mul_one] using
        actualOuter_same_all_cartesian_weighted_rates_multiply S a b 2 1 L P aS bS ur bp) WW
  have d₂:actualOuterAllCartesianWeightedRates (fun x=>v x*v x) 3 LL:=
    c30rTod5_the_same_native_weight_can_weaken_its_independent_radial_order _ LL 3 4 (by norm_num)
      (by
        rw [show LL=(fun x:V=>L x*L x) from funext (fun x=>pow_two (L x))]
        exact actualOuter_same_all_cartesian_weighted_rates_multiply S v v 2 2 L L vs vs vr vr) LL0
  have d₃:actualOuterAllCartesianWeightedRates (fun x=>μ^2*(1-f x)*(q x*q x)) 3 LL:=
    c30rTod5_the_true_weighted_word_limit_can_change_to_a_larger_fixed_native_weight _ P LL 3
      (actualOuter_same_pure_word_rates_multiply S _ _ 1 2
        (contDiffOn_const.mul (contDiffOn_const.sub fs)) (qS.mul qS)
        (actualOuter_same_pure_word_rates_multiply S _ _ 0 1 contDiffOn_const (contDiffOn_const.sub fs)
          (actualOuter_same_constant_has_pure_order_zero (μ^2)) fr)
        (actualOuter_same_pure_word_rates_multiply S q q 1 1 qS qS
          (actualOuter_same_pole_has_pure_all_word_rate 1) (actualOuter_same_pole_has_pure_all_word_rate 1))) LP
  have G3:actualOuterAllCartesianWeightedRates G 3 LL:=
    actualOuter_same_weighted_word_rate_add_on_end S _ _ 3 LL ((aS.mul bS).add (vs.mul vs))
      ((contDiffOn_const.mul (contDiffOn_const.sub fs)).mul (qS.mul qS))
      (actualOuter_same_weighted_word_rate_add_on_end S _ _ 3 LL (aS.mul bS) (vs.mul vs) d₁ d₂) d₃
  have rad:ContDiff ℝ ∞ (fun x:V=>‖x‖^2):=by
    rw [show (fun x:V=>‖x‖^2)=(fun x=>∑i:Ix3,(x i)^2) from funext EuclideanSpace.real_norm_sq_eq]
    refine contDiffOn_univ.mp (ContDiffOn.sum (fun i _=>?_))
    let A:V→L[ℝ]ℝ:=EuclideanSpace.proj i
    exact (A.contDiff.pow 2).contDiffOn
  let F:=fun x=>(1/f x)*(‖x‖^2*G x)
  have FS:ContDiffOn ℝ ∞ F O:=fiS.mul (rad.contDiffOn.mul gS)
  have FR:actualOuterAllCartesianWeightedRates F 1 LL:=
    by
      simpa only [actualOuterPureWeight,one_mul,zero_add] using
        actualOuter_same_all_cartesian_weighted_rates_multiply S (fun x=>1/f x) (fun x=>‖x‖^2*G x)
          0 1 P LL fiS (rad.contDiffOn.mul gS) fi
          (c30rTod5_the_literal_squared_radius_removes_two_graded_orders_without_losing_the_true_cartesian_weight
            G LL S 1 gS G3)
  have read:EqOn F (fun x=>χ x-μ^2) O:=by
    intro x hx
    have far:S<‖x‖:=hx
    have rp:0<‖x‖:=zero_lt_one.trans (S1.trans_lt far)
    have fp:0<f x:=(by norm_num:(0:ℝ)<1/2).trans_le (fbox x far).1
    change (1/f x)*(‖x‖^2*((u x-μ*(‖x‖)⁻¹)*(u x+μ*(‖x‖)⁻¹)+v x*v x+
      μ^2*(1-f x)*((1*(‖x‖)⁻¹)*(1*(‖x‖)⁻¹))))=‖x‖^2*(u x^2+v x^2)/f x-μ^2
    field_simp [rp.ne',fp.ne'] <;> ring
  have literal:EqOn (fun x=>F x+μ^2) χ O:=by
    intro x hx
    change F x+μ^2=χ x
    rw [read hx,sub_add_cancel]
  have smoothsum:ContDiffOn ℝ ∞ (fun x=>F x+μ^2) O:=FS.add contDiffOn_const
  have χS:ContDiffOn ℝ ∞ χ O:=smoothsum.congr (fun x hx=>(literal hx).symm)
  have χ1:actualOuterAllCartesianWeightedRates (fun x=>χ x-μ^2) 1 LL:=
    actualOuter_same_weighted_word_rate_congr_on_end S _ _ 1 LL read FR
  refine ⟨χS,?_,χ1⟩
  exact actualOuter_same_weighted_word_rate_congr_on_end S (fun x=>F x+μ^2) χ 0 P
    literal
    (actualOuter_same_weighted_word_rate_add_on_end S F (fun _=>μ^2) 0 P FS contDiffOn_const
      (c30rTod5_the_lesser_log_square_weight_pays_the_previous_pure_order_after_one_true_tail _ 0 FR)
      (actualOuter_same_constant_has_pure_order_zero (μ^2)))

#print axioms c30rTod5_the_literal_complex_Ernst_mass_monopole_owns_the_full_graded_normalized_optical_radius
end
end EMClassification.Tod4
