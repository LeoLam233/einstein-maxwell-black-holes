import TOD2_FORWARD_KN_ACTUAL_ONE_ORIGINAL_GENUINE_MATCH_DETERMINES_BOTH_TRUE_END_CHARGES_WITH_ONE_COMMON_ORIENTATION_SIGN_M26
import TOD2_FORWARD_KN_ACTUAL_REVERSING_THE_TRUE_GLOBAL_SPATIAL_FRAME_GIVES_AN_ORIGINAL_FULL_MATCH_AT_THE_NEGATIVE_DUALITY_ANGLE_M26
import TOD2_FORWARD_ACTUAL_NEGATING_THE_ORIGINAL_ORIENTATION_NEGATES_ITS_SINGLE_HODGE_AND_ALL_SIGNED_ELECTRIC_SPHERE_FLUXES_M23
import TOD2_FORWARD_KN_ACTUAL_FIXED_SIGNED_ORIGINAL_END_CHARGES_COMPLETE_THE_WHOLE_SINGLE_KN_PUBLIC_BRANCH_M22

/-! From the original unmarked g/T/F match alone, recover the entire
public forward conclusion including both true signed charges, actual
ADM mass, connected inner-end count, angular-momentum calibration,
and its extremal or nonextremal horizon type. The orientation case is
decided on the genuine selected end, not added to the hypothesis. -/
namespace EMClassification.KNParameters
open Set Function KNConverse
open scoped ContDiff Manifold Topology
noncomputable section
set_option autoImplicit false
local notation "E" => SpaceTimeModel
variable {M S:Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold STModel ∞ M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S] [IsManifold CutModel ∞ S]

theorem kn_actual_every_genuine_Kerr_Newman_identification_proves_the_entire_original_exterior_classification
    (H:ClassificationInput (M:=M) (S:=S)) (p:KNParameters) (α θ:ℝ) (m:MatchesElectricKNAt H p α θ) :
    ExteriorClassificationConclusion H := by
  obtain ⟨e,B,sign,dual,R,rH,read⟩:=p.kn_actual_one_genuine_match_fixes_a_common_signed_read_of_its_two_physical_fields_on_all_original_end_spheres H α θ m
  rcases sign with rfl|rfl
  · apply p.kn_actual_a_true_match_with_the_original_oriented_charge_pair_completes_the_full_public_single_branch H α θ m
    refine ⟨B,dual,R,rH,?_⟩
    intro r hr
    simpa only [one_mul] using read r hr
  · apply p.kn_actual_a_true_match_with_the_original_oriented_charge_pair_completes_the_full_public_single_branch H α (-θ)
      (p.kn_actual_the_very_same_original_exterior_matches_the_opposite_duality_angle_in_its_spatial_parity_chart H α θ m)
    refine ⟨-B,actual_negating_one_original_orientation_gives_one_physical_Hodge_on_the_entire_same_DOC _ _ _ B dual,R,rH,?_⟩
    intro r hr
    obtain ⟨q,s⟩:=read r hr
    rw [actual_original_sphere_flux_of_negative_two_field_is_its_exact_negative,q,s,Real.cos_neg,Real.sin_neg]
    simp

end
end EMClassification.KNParameters
#print axioms EMClassification.KNParameters.kn_actual_every_genuine_Kerr_Newman_identification_proves_the_entire_original_exterior_classification
