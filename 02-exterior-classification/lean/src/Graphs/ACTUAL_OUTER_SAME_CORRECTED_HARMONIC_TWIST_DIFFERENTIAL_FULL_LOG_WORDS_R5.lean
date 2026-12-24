import TOD4_GRAPH_ACTUAL_OUTER_SAME_INVERSE_FLAT_DEFECT_PURE_ALL_PHYSICAL_WORDS_R5
import TOD4_GRAPH_ACTUAL_OUTER_SAME_WRITTEN_HARMONIC_SLOT_SMOOTHNESS_R4
import TOD4_GRAPH_ACTUAL_SAME_HARMONIC_KOMAR_CURL_HAS_PHYSICAL_GRADED_WORDS_R5
import TOD4_GRAPH_ACTUAL_SAME_TWIST_LOG_ALL_WORDS_FROM_CORRECTED_DIFFERENTIAL

open Set Filter Function Metric Matrix
open scoped Topology ContDiff BigOperators
namespace EMClassification.Tod4
open EMClassification.Tod3.RestHarmonic
noncomputable section

set_option maxHeartbeats 1700000 in
/-- The true corrected twist derivative of the actual written
harmonic end has the full original logarithmic rate at every
Cartesian order. The unique logarithmic head is the true spatial
curl; all inverse-defect and electromagnetic terms are purely
of order three before being added to the logarithmic head. -/
theorem actualOuter_same_critical_chart_corrected_twist_native_full_log_words
    {V : Set SpaceTimeModel} {C : RestActualStationaryChart V} {τ S : ℝ}
    (L : RestActualCriticalPhysicalData C τ S)
    (tail : ∀ x : SpaceModel,S<‖x‖ → restTimeWrittenSlice τ x∈V)
    (i : Ix3) :
    ∀ J : List Ix3,restActualOrdinaryLogRate
      (restTrueCartesianIterated J (fun x=>restActualWrittenCorrectedTwist C.metric C.electric C.magnetic
        C.orientation (restTimeWrittenSlice τ x) i.succ)) (J.length+3) := by
  let U := restActualExteriorOpen S
  let z := restTimeWrittenSlice τ
  let G := fun x=>C.metric (z x)
  let Q := fun x=>(G x)⁻¹
  let F := originalRestFlatMetric
  let D := fun x=>Q x-F
  let B := fun x=>restWrittenTimeExterior C.metric (z x)
  let ρ := fun x=>Real.sqrt (-(G x).det)
  let q := actualOuterTwistCyclicPair i
  let j := q.1.succ
  let k := q.2.succ
  let φ := fun m x=>C.potential m (z x)
  let dφ := fun m x=>chartPartial (C.potential m) (z x) i.succ
  obtain ⟨_,QS,BS,RS⟩ :=
    actualOuter_same_harmonic_chart_metric_inverse_curl_and_density_are_native_smooth (C:=C) tail
  have DS : actualOuterSameWrittenMatrixSmooth D S := fun a b=>(QS a b).sub contDiffOn_const
  obtain ⟨QR,RR⟩ := actualOuter_same_critical_chart_inverse_and_density_all_native_pure_rates L tail
  have DR : actualOuterSameWrittenMatrixPureRate D 1 := fun a b=>
    actualOuter_same_critical_inverse_flat_defect_has_all_native_pure_words L tail a b
  obtain ⟨BR,BL⟩ := actualOuter_same_critical_chart_Komar_curl_native_graded_words L tail
  obtain ⟨Fs,Fr⟩ := actualOuter_same_written_true_matrix_constant_pure F S
  obtain ⟨Qs,Qt⟩ := actualOuter_same_written_true_matrix_transpose_preserves_pure_rates Q S 0 QS QR
  obtain ⟨Ds,Dt⟩ := actualOuter_same_written_true_matrix_transpose_preserves_pure_rates D S 1 DS DR
  obtain ⟨P_s,P_r⟩ := actualOuter_same_written_true_matrix_mul_smooth_and_pure D B S 1 2 DS BS DR BR
  obtain ⟨M_s,M_r⟩ := actualOuter_same_written_true_matrix_mul_smooth_and_pure
    (fun x=>D x*B x) (fun x=>(Q x).transpose) S 3 0 P_s Qs P_r Qt
  obtain ⟨N_s,N_r⟩ := actualOuter_same_written_true_matrix_mul_smooth_and_pure (fun _=>F) B S 0 2 Fs BS Fr BR
  obtain ⟨T_s,T_r⟩ := actualOuter_same_written_true_matrix_mul_smooth_and_pure
    (fun x=>F*B x) (fun x=>(D x).transpose) S 2 1 N_s Ds N_r Dt
  let M := fun x=>(D x*B x*(Q x).transpose) j k
  let T := fun x=>(F*B x*(D x).transpose) j k
  let base := fun x=>B x j k+(M x+T x)
  have ts : ContDiffOn ℝ ∞ (fun x=>M x+T x) U := (M_s j k).add (T_s j k)
  have tr : actualOuterAllCartesianWeightedRates (fun x=>M x+T x) 3 actualOuterPureWeight :=
    actualOuter_same_weighted_word_rate_add_on_end S M T 3 _ (M_s j k) (T_s j k) (M_r j k) (T_r j k)
  have baseS : ContDiffOn ℝ ∞ base U := (BS j k).add ts
  have baseL : actualOuterAllCartesianWeightedRates base 3 actualOuterLogWeight :=
    actualOuter_same_weighted_word_rate_add_on_end S (fun x=>B x j k) _ 3 _ (BS j k) ts (BL q.1 q.2)
      (actualOuter_same_pure_weight_can_pay_log_at_same_order _ _ tr)
  let signedρ := fun x=>C.orientation*ρ x
  have signedS : ContDiffOn ℝ ∞ signedρ U := contDiffOn_const.mul RS
  have signedR : actualOuterAllCartesianWeightedRates signedρ 0 actualOuterPureWeight :=
    actualOuter_same_pure_word_rates_multiply S _ _ 0 0 contDiffOn_const RS
      (actualOuter_same_constant_has_pure_order_zero C.orientation) RR
  let em := fun x=>φ false x*dφ true x-φ true x*dφ false x
  have φS (m : Bool) : ContDiffOn ℝ ∞ (φ m) U :=
    rest_original_stationary_state_smooth C τ (Sum.inr m) U (fun x X=>tail x X)
  have dφS (m : Bool) : ContDiffOn ℝ ∞ (dφ m) U :=
    actualOuter_same_harmonic_native_slot_derivative_restricts_to_true_cut (C:=C) tail (C.potential m)
      (by
        cases m
        · exact C.electricSmooth
        · exact C.magneticSmooth) i.succ
  have φR (m : Bool) : actualOuterAllCartesianWeightedRates (φ m) 1 actualOuterPureWeight :=
    (actualOuter_same_critical_chart_full_physical_state_and_mixed_rates L tail).1 (Sum.inr m)
  have dφR (m : Bool) : actualOuterAllCartesianWeightedRates (dφ m) 2 actualOuterPureWeight := by
    apply actualOuter_same_weighted_word_rate_congr_on_end S (graphDir (endUnitAxis i) (φ m)) _ 2 _ ?_
      (actualOuter_same_all_cartesian_rate_derivative _ 1 _ (φR m) i)
    intro x X
    have Cs : ContDiffOn ℝ ∞ (C.potential m) V := by
      cases m
      · exact C.electricSmooth
      · exact C.magneticSmooth
    exact rest_actual_on_same_slice_spatial_derivative (C.potential m) τ x
      ((Cs.contDiffAt (C.isOpen.mem_nhds (tail x X))).differentiableAt (by simp)) i
  have EMs : ContDiffOn ℝ ∞ em U := ((φS false).mul (dφS true)).sub ((φS true).mul (dφS false))
  have EMr : actualOuterAllCartesianWeightedRates em 3 actualOuterPureWeight :=
    actualOuter_same_weighted_word_rate_sub_in_pure_or_log_end S _ _ 3 _
      ((φS false).mul (dφS true)) ((φS true).mul (dφS false))
      (actualOuter_same_pure_word_rates_multiply S _ _ 1 2 (φS false) (dφS true) (φR false) (dφR true))
      (actualOuter_same_pure_word_rates_multiply S _ _ 1 2 (φS true) (dφS false) (φR true) (dφR false))
  have eq : EqOn (fun x=>signedρ x*base x-2*em x)
      (fun x=>restActualWrittenCorrectedTwist C.metric C.electric C.magnetic C.orientation (z x) i.succ) U := by
    intro x _
    have E := actualOuter_same_native_corrected_twist_differential_has_exact_weighted_split
      C.metric C.electric C.magnetic C.orientation (z x) i
    change _=C.orientation*ρ x*(B x j k+((D x*B x*(Q x).transpose)+(F*B x*(D x).transpose)) j k)-
      2*(φ false x*dφ true x-φ true x*dφ false x) at E
    rw [Matrix.add_apply] at E
    exact E.symm
  apply (actualOuter_same_remainder_log_rate_conversion _ _).mp
  apply actualOuter_same_weighted_word_rate_congr_on_end S _ _ 3 actualOuterLogWeight eq
  apply actualOuter_same_weighted_word_rate_sub_in_pure_or_log_end S _ _ 3 actualOuterLogWeight
    (signedS.mul baseS) (contDiffOn_const.mul EMs)
  · exact actualOuter_same_pure_log_word_rates_multiply S _ _ 0 3 signedS baseS signedR baseL
  · exact actualOuter_same_pure_weight_can_pay_log_at_same_order _ _
      (actualOuter_same_pure_word_rates_multiply S _ _ 0 3 contDiffOn_const EMs
        (actualOuter_same_constant_has_pure_order_zero 2) EMr)

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualOuter_same_critical_chart_corrected_twist_native_full_log_words

