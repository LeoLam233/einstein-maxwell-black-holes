import C30RTod5ARealPositiveBackgroundCoefficientRetainsItsPureJetsAndItsFixedPhysicalLogWeightsR2
import C30RTod5TheTrueSquaredCartesianRadiusPreservesGradedNativeWordRatesWithoutDroppingLogWeightsR2

namespace EMClassification.Tod4
open Set Filter Function Metric Matrix
open Tod3.RestHarmonic Tod3.SpinClifford
open scoped Topology ContDiff BigOperators Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1650000
local notation "E" => SpaceModel
local notation "P" => actualOuterPureWeight
local notation "L" => actualOuterLogWeight
local notation "W" => c30rTod5TruePhysicalLogSquareWeight

theorem c30rTod5_the_true_horizontal_optical_rank_one_Gram_owns_both_full_original_ADM_metric_asymptotics
    (γ h:SpatialCov2)(l χ:E→ℝ)(V:E→Ix3→ℝ)(R δ C m:ℝ)(R1:1≤R)(δp:0<δ)(C0:0≤C)
    (χS:ContDiffOn ℝ ∞ χ (restActualExteriorOpen R))
    (χ0:actualOuterAllCartesianWeightedRates χ 0 P)
    (χ1:actualOuterAllCartesianWeightedRates (fun x=>χ x-m^2) 1 W)
    (lp:∀x:E,R<‖x‖→0<l x ∧ δ≤χ x ∧ χ x≤C)
    (shape:∀x:E,R<‖x‖→χ x=‖x‖^2/(l x)^2)
    (γS:∀i j,ContDiffOn ℝ ∞ (fun x=>γ x i j) (restActualExteriorOpen R))
    (γ2:∀i j,actualOuterAllCartesianWeightedRates (fun x=>γ x i j-(1:Matrix Ix3 Ix3 ℝ) i j) 2 L)
    (v:∀i,ContDiffOn ℝ ∞ (fun x=>V x i) (restActualExteriorOpen R) ∧
      actualOuterAllCartesianWeightedRates (fun x=>V x i) 2 L)
    (rank:∀x:E,R<‖x‖→∀i j,(l x)^2*h x i j=γ x i j-(l x)^2*V x i*V x j):
    (∀i j,ContDiffOn ℝ ∞ (fun x=>(l x)^2*h x i j) (restActualExteriorOpen R) ∧
      actualOuterAllCartesianWeightedRates (fun x=>(l x)^2*h x i j-(1:Matrix Ix3 Ix3 ℝ) i j) 2 W) ∧
    (∀i j,ContDiffOn ℝ ∞ (fun x=>‖x‖^2*h x i j) (restActualExteriorOpen R) ∧
      actualOuterAllCartesianWeightedRates (fun x=>‖x‖^2*h x i j-m^2*(1:Matrix Ix3 Ix3 ℝ) i j) 1 W) ∧
    ∀i j,actualOuterAllCartesianWeightedRates (fun x=>(l x)^2*V x i*V x j) 2 W:=by
  let O:=restActualExteriorOpen R
  have w0(x:E)(_hx:1≤‖x‖):0≤W x:=sq_nonneg _
  have wL(x:E)(hx:1≤‖x‖):L x≤W x:=by
    have a:1≤L x:=le_add_of_nonneg_right (Real.log_nonneg hx)
    unfold c30rTod5TruePhysicalLogSquareWeight
    exact (pow_one _).symm.trans_le (pow_le_pow_right₀ a (by norm_num))
  have rad:ContDiff ℝ ∞ (fun x:E=>‖x‖^2):=by
    rw [show (fun x:E=>‖x‖^2)=(fun x=>∑i:Ix3,(x i)^2) from funext EuclideanSpace.real_norm_sq_eq]
    refine contDiffOn_univ.mp (ContDiffOn.sum (fun i _=>?_))
    let A:E→L[ℝ]ℝ:=EuclideanSpace.proj i
    exact (A.contDiff.pow 2).contDiffOn
  obtain ⟨invS,inv0⟩:=c30rTod5_every_same_real_optical_background_smooth_read_keeps_its_pure_zero_order_from_its_fixed_compact_values
    χ (fun t=>1/t) R δ C R1 δp C0 χS χ0 (fun x hx=>(lp x hx).2)
      (contDiffOn_const.div contDiffOn_id (fun x hx=>(show 0<x from hx).ne'))
  let g:=fun (i j:Ix3) x=>(1/χ x)*(‖x‖^2*(V x i*V x j))
  have gS(i j:Ix3):ContDiffOn ℝ ∞ (g i j) O:=invS.mul (rad.contDiffOn.mul ((v i).1.mul (v j).1))
  have gE(i j:Ix3):EqOn (g i j) (fun x=>(l x)^2*V x i*V x j) O:=by
    intro x hx
    have rx:0<‖x‖:=zero_lt_one.trans (R1.trans_lt hx)
    have lx:0<l x:=(lp x hx).1
    change (1/χ x)*(‖x‖^2*(V x i*V x j))=(l x)^2*V x i*V x j
    rw [shape x hx]
    field_simp [rx.ne',lx.ne'] <;> ring
  have g2(i j:Ix3):actualOuterAllCartesianWeightedRates (g i j) 2 W:=by
    let b:=fun x=>V x i*V x j
    have bs:ContDiffOn ℝ ∞ b O:=(v i).1.mul (v j).1
    have bp:actualOuterAllCartesianWeightedRates b 4 W:=by
      rw [show W=(fun x:E=>L x*L x) from funext (fun x=>pow_two (L x))]
      exact actualOuter_same_all_cartesian_weighted_rates_multiply R (fun x=>V x i) (fun x=>V x j) 2 2 L L
          (v i).1 (v j).1 (v i).2 (v j).2
    have bm:=c30rTod5_the_literal_squared_radius_removes_two_graded_orders_without_losing_the_true_cartesian_weight
      b W R 2 bs bp
    simpa only [g,actualOuterPureWeight,one_mul,zero_add] using
      actualOuter_same_all_cartesian_weighted_rates_multiply R (fun x=>1/χ x) (fun x=>‖x‖^2*b x)
        0 2 P W invS (rad.contDiffOn.mul bs) inv0 bm
  let I:Matrix Ix3 Ix3 ℝ:=1
  let s:=fun (i j:Ix3) x=>γ x i j-I i j+(-1:ℝ)*g i j x
  have sS(i j:Ix3):ContDiffOn ℝ ∞ (s i j) O:=
    ((γS i j).sub contDiffOn_const).add (contDiffOn_const.mul (gS i j))
  have s2(i j:Ix3):actualOuterAllCartesianWeightedRates (s i j) 2 W:=by
    refine actualOuter_same_weighted_word_rate_add_on_end R _ _ 2 W
      ((γS i j).sub contDiffOn_const) (contDiffOn_const.mul (gS i j))
      (c30rTod5_the_true_weighted_word_limit_can_change_to_a_larger_fixed_native_weight _ L W 2 (γ2 i j) wL) ?_
    simpa only [actualOuterPureWeight,one_mul,zero_add] using
      actualOuter_same_all_cartesian_weighted_rates_multiply R (fun _=> -1) (g i j) 0 2 P W
        contDiffOn_const (gS i j) (actualOuter_same_constant_has_pure_order_zero (-1)) (g2 i j)
  have sEq(i j:Ix3):EqOn (s i j) (fun x=>(l x)^2*h x i j-I i j) O:=by
    intro x hx
    dsimp only [s]
    rw [gE i j hx,rank x hx i j]
    ring
  have confS(i j:Ix3):ContDiffOn ℝ ∞ (fun x=>(l x)^2*h x i j) O:=by
    have Ls:ContDiffOn ℝ ∞ (fun x=>s i j x+I i j) O:=(sS i j).add contDiffOn_const
    refine Ls.congr (fun x hx=>?_ )
    change (l x)^2*h x i j=s i j x+I i j
    rw [sEq i j hx,sub_add_cancel]
  refine ⟨fun i j=>⟨confS i j,actualOuter_same_weighted_word_rate_congr_on_end R _ _ 2 W (sEq i j) (s2 i j)⟩,
    ?_,fun i j=>actualOuter_same_weighted_word_rate_congr_on_end R _ _ 2 W (gE i j) (g2 i j)⟩
  intro i j
  let b:=fun x=>χ x*s i j x+(χ x-m^2)*I i j
  have bS:ContDiffOn ℝ ∞ b O:=(χS.mul (sS i j)).add ((χS.sub contDiffOn_const).mul contDiffOn_const)
  have b1:actualOuterAllCartesianWeightedRates b 1 W:=by
    refine actualOuter_same_weighted_word_rate_add_on_end R _ _ 1 W (χS.mul (sS i j))
      ((χS.sub contDiffOn_const).mul contDiffOn_const) ?_ ?_
    · apply c30rTod5_the_same_native_weight_can_weaken_its_independent_radial_order _ W 1 2 (by norm_num) _ w0
      simpa only [actualOuterPureWeight,one_mul,zero_add] using
        actualOuter_same_all_cartesian_weighted_rates_multiply R χ (s i j) 0 2 P W
          χS (sS i j) χ0 (s2 i j)
    · simpa only [actualOuterPureWeight,mul_one,add_zero] using
        actualOuter_same_all_cartesian_weighted_rates_multiply R (fun x=>χ x-m^2) (fun _=>I i j)
          1 0 W P (χS.sub contDiffOn_const) contDiffOn_const χ1
          (actualOuter_same_constant_has_pure_order_zero (I i j))
  have bEq:EqOn b (fun x=>‖x‖^2*h x i j-m^2*I i j) O:=by
    intro x hx
    dsimp only [b]
    rw [sEq i j hx,shape x hx]
    field_simp [(lp x hx).1.ne'] <;> ring
  have bSmooth:ContDiffOn ℝ ∞ (fun x=>‖x‖^2*h x i j) O:=by
    have Ls:ContDiffOn ℝ ∞ (fun x=>b x+m^2*I i j) O:=bS.add contDiffOn_const
    refine Ls.congr (fun x hx=>?_ )
    change ‖x‖^2*h x i j=b x+m^2*I i j
    rw [bEq hx,sub_add_cancel]
  exact ⟨bSmooth,actualOuter_same_weighted_word_rate_congr_on_end R _ _ 1 W bEq b1⟩

#print axioms c30rTod5_the_true_horizontal_optical_rank_one_Gram_owns_both_full_original_ADM_metric_asymptotics
end
end EMClassification.Tod4
