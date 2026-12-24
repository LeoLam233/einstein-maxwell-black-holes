import TOD4_GRAPH_ACTUAL_OUTER_SAME_NORMALIZED_REAL_MONOPOLE_LOG_SLOTS_R3
import TOD4_GRAPH_ACTUAL_REST_CARTESIAN_GRADED_SUM_AND_RATE_WEAKENING_R3

open Set Filter Function Metric
open scoped Topology ContDiff
namespace EMClassification.Tod4
open EMClassification.Tod3.RestHarmonic
noncomputable section

set_option maxHeartbeats 1100000 in
/-- A genuine order-two physical logarithmic defect pays all
prescribed Fréchet derivative orders of the literally centered
annular profile multiplied by the fixed centre radius. The
positive-order bounds hold before any graph is selected. -/
theorem actualOuter_same_order_two_log_slot_pays_true_scaled_annular_frechet_jets
    (f : SpaceModel→ℝ) (S : ℝ) (N : ℕ)
    (FS : ContDiffOn ℝ ∞ f (restActualExteriorOpen S))
    (L : actualOuterAllCartesianWeightedRates f 2 actualOuterLogWeight) :
    ∃ T≥2,∃ D≥1,∀ x : SpaceModel,T<‖x‖→
      let P := fun y=>‖x‖*f (actualGraphOuterDilation x (‖x‖/4) y)
      ContDiffOn ℝ ∞ P (ball (0:SpaceModel) 2) ∧
      ∀ y∈ball (0:SpaceModel) 2,∀ j,1≤j→j≤N→‖iteratedFDeriv ℝ j P y‖≤D^j := by
  have L' : ∀ I : List Ix3,restActualOrdinaryLogRate
      (restTrueCartesianIterated I (fun z=>f z-restActualPureMonopole 0 z)) (I.length+2) := by
    have H := (actualOuter_same_remainder_log_rate_conversion f 2).1 L
    simpa only [restActualPureMonopole,zero_mul,sub_zero] using H
  obtain ⟨A,A2,B,B0,H⟩ :=
    actualOuter_same_normalized_physical_monopole_and_log_remainder_uniform_words f 0 S N FS L'
  let T := max A (2*S)
  let D := 1+(3:ℝ)^N*B
  have D1 : 1≤D := le_add_of_nonneg_right (by positivity)
  have T2 : 2≤T := A2.trans (le_max_left _ _)
  refine ⟨T,T2,D,D1,?_⟩
  intro x X P
  let r := ‖x‖
  let p := actualGraphOuterDilation x (r/4)
  let U := ball (0:SpaceModel) 2
  have rp : 0<r := (by norm_num : (0:ℝ)<2).trans_le (T2.trans X.le)
  have xS : 2*S<r := (le_max_right _ _).trans_lt X
  have pS : MapsTo p U (restActualExteriorOpen S) := fun y Y=>by
    change S<‖p y‖
    have K := (rest_actual_outer_affine_annulus_comparability x y rp Y).1
    change r/2≤‖p y‖ at K
    linarith only [K,xS]
  have pC : ContDiffOn ℝ ∞ p U := (contDiff_const.add (contDiff_id.const_smul (r/4))).contDiffOn
  have PC : ContDiffOn ℝ ∞ P U := contDiffOn_const.mul (FS.comp pC pS)
  refine ⟨PC,fun y Y j j1 jN=>?_⟩
  calc
    _≤(3:ℝ)^j*B := actualOuter_native_iterated_jet_norm_from_original_cartesian_words U isOpen_ball
      P PC j y Y B B0 (fun I IJ=>H x ((le_max_left _ _).trans_lt X) y Y I (IJ.symm ▸ jN))
    _≤(3:ℝ)^N*B := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) jN) B0
    _≤D := le_add_of_nonneg_left zero_le_one
    _=D^1 := (pow_one D).symm
    _≤D^j := pow_le_pow_right₀ D1 j1

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualOuter_same_order_two_log_slot_pays_true_scaled_annular_frechet_jets
