import TOD2_FORWARD_RN_ACTUAL_ELECTRIC_SINGLE_MP_POLE_AND_EXTREME_RN_FARADAY_ARE_THE_SAME_NATIVE_TWO_FORM_M24
import TOD2_FORWARD_RN_ACTUAL_TRANSLATING_THE_TRUE_MP_MATCH_TO_RN_PRESERVES_ITS_EXACT_INVERSE_JACOBIAN_M23
import TOD2_FORWARD_KN_ACTUAL_NATIVE_INVERSE_METRIC_GENERATOR_AND_FARADAY_ARE_SUFFICIENT_FOR_PUBLIC_MATCH_M19
import TOD2_FORWARD_MP_ACTUAL_ONE_ROTATED_HODGE_FOR_EVERY_MATCHED_ORIGINAL_DOC_M11
import TOD2_FORWARD_MP_ACTUAL_TRUE_MATCHING_CHART_READS_ORIGINAL_ADM_TOTAL_MASS_M15
import TOD2_REALIZATION_KN_ACTUAL_CARTESIAN_HODGE_GLOBAL_EVEN_AT_POLES_R4_M4
import TOD2_REALIZATION_KN_ACTUAL_NATIVE_CARTESIAN_DYONIC_LINEARITY_AND_TIME_R2_M1

/-! The same translated real one-pole fields, including their physical
Hodge rotation, read as the entire public extreme electric-normal-form
KN solution on its actual Boyer–Lindquist product with the same clock. -/
namespace EMClassification.MPCenters
open Set Function ConverseGlue KNConverse Tod4
open scoped Manifold ContDiff Topology
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
local notation "E" => SpaceTimeModel
variable {M S:Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold STModel ∞ M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S] [IsManifold CutModel ∞ S]

theorem mp_actual_single_pole_whole_signed_pencil_is_the_same_RN_dyonic_field
    (P:MPCenters 1) (z:knActualShiftedFourCartesianOpen P.mpActualExtremeRN.toPhysicalConverse)
    (a b:ℝ) :
    P.actualMPMarkedPencil a b (z.val+P.mpActualSingleWrittenCenter)=
      knActualCartesianWrittenFaraday P.mpActualExtremeRN.toPhysicalConverse (P.mass 0*a) (P.mass 0*b) z.val := by
  let w:=z.val+P.mpActualSingleWrittenCenter
  let K:=P.mpActualExtremeRN.toPhysicalConverse
  let m:=P.mass 0
  have g:=P.mp_actual_single_pole_both_native_metrics_agree_at_the_two_actual_translated_points z.val
  have f:=P.mp_actual_one_pole_Maxwell_is_exactly_electric_extreme_RN_on_the_entire_true_cartesian_exterior z
  have d:=kn_actual_same_Cartesian_Faraday_physical_dual_rotates_both_charges_everywhere K m 0 z
  rw [neg_zero] at d
  ext i j
  have s (q e:ℝ):knActualCartesianWrittenFaraday K q e z.val i j=
    q*knActualCartesianWrittenFaraday K 1 0 z.val i j+e*knActualCartesianWrittenFaraday K 0 1 z.val i j:=by
    simpa only [chartB_axes] using kn_actual_same_writing_dyonic_F_is_linear_in_signed_charges K q e z (eAxis i) (eAxis j)
  change a*P.actualMPFullNativeFaraday w i j+b*physicalPointDual (P.actualMPFullNativeMetric w) (P.actualMPFullNativeFaraday w) 1 i j=_
  rw [g,f,d,s m 0,s 0 m,s (m*a) (m*b)]
  ring

theorem mp_actual_one_pole_real_exterior_match_recognizes_extreme_Reissner_Nordstrom_in_public_KN_parameters
    (H:ClassificationInput (M:=M) (S:=S)) (P:MPCenters 1) (α θ:ℝ) (C:ChartDiffeo H.outside (MPregion P))
    (original:MatchesMPInAt H P α θ C) : MatchesElectricKNAt H P.mpActualExtremeRN α θ := by
  let F:=P.mpActualCenteredExtremeRNMatchChart H.outside C
  apply KNParameters.kn_actual_a_true_inverse_rest_chart_and_the_tensors_are_sufficient_for_the_public_KN_match
    H P.mpActualExtremeRN α θ rfl original.1 F
  obtain ⟨D,_,field⟩:=P.mp_actual_forward_one_original_Hodge_and_both_inverse_pulls H α θ C original
  intro z
  let w:=z.val+P.mpActualSingleWrittenCenter
  have W:w∈MPregion P:=(P.mp_actual_single_pole_translated_exterior_is_the_full_true_extreme_KN_native_exterior z.val).2 z.property
  obtain ⟨pt,J⟩:=P.mp_actual_centered_extreme_inverse_map_has_the_true_translated_original_full_Jacobian H.outside C z
  change mfderiv STModel STModel F.invFun z.val=mfderiv STModel STModel C.invFun w at J
  change F.invFun z.val=C.invFun w at pt
  change mfderiv STModel STModel F.invFun z.val (eAxis 0)=α • H.T (F.invFun z.val) ∧ _
  rw [pt,J]
  obtain ⟨clock,metric⟩:=P.mp_actual_matching_exterior_real_inverse_rest_chart_reads_same_T_and_metric H α θ C original w W
  refine ⟨clock,?_⟩
  intro u v
  have eqg:=P.mp_actual_single_pole_both_native_metrics_agree_at_the_two_actual_translated_points z.val
  have eqf:=P.mp_actual_single_pole_whole_signed_pencil_is_the_same_RN_dyonic_field z (Real.cos θ) (Real.sin θ)
  constructor
  · exact (metric u v).trans (by simp only [chartB_eval,eqg,w])
  · exact ((field w W u v).1).trans (by simp only [chartB_eval,eqf,w];rfl)

end
end EMClassification.MPCenters
#print axioms EMClassification.MPCenters.mp_actual_single_pole_whole_signed_pencil_is_the_same_RN_dyonic_field
#print axioms EMClassification.MPCenters.mp_actual_one_pole_real_exterior_match_recognizes_extreme_Reissner_Nordstrom_in_public_KN_parameters
