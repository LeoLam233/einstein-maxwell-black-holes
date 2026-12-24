import TOD2_FORWARD_KN_ACTUAL_PUBLISHED_MATCH_IDENTIFIES_REAL_OUTER_END_AND_ONE_HORIZON_SIDE_M21
import TOD2_FORWARD_KN_ACTUAL_ANY_TRUE_MATCH_READS_THE_KN_ADM_MASS_ON_THE_ORIGINAL_MARKED_END_M19
import TOD2_KN_MODEL_CALIBRATION_PUBLISHED_MOMENT_M6
import TOD2_REALIZATION_KN_ACTUAL_PUBLISHED_GEOMETRIC_END_DEGENERACY_R3

/-! Explicit downstream frontier of the one-KN public classification.
Apart from the actual full match, the sole remaining input to this
interface is the original selected-end charge read in its physical
handedness. All mass, angular momentum, horizon and ends are derived. -/
namespace EMClassification.KNParameters
open Set Function KNConverse
open scoped ContDiff Manifold Topology
noncomputable section
set_option autoImplicit false
local notation "E" => SpaceTimeModel
variable {M S:Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold STModel ∞ M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S] [IsManifold CutModel ∞ S]

theorem kn_actual_a_true_match_with_the_original_oriented_charge_pair_completes_the_full_public_single_branch
    (H:ClassificationInput (M:=M) (S:=S)) (p:KNParameters) (α θ:ℝ) (m:MatchesElectricKNAt H p α θ)
    (charge:OriginalCharges H (p.electric*Real.cos θ) (p.electric*Real.sin θ)) :
    ExteriorClassificationConclusion H := by
  obtain ⟨_,T,selected,inner,_⟩:=p.kn_actual_any_genuine_public_matching_identifies_both_actual_orbit_ends_and_the_full_horizon_side H α θ m
  obtain ⟨B,read⟩:=charge
  exact ⟨T none,selected,1,Nat.zero_lt_succ 0,inner,_,_,p.mass,α,B,read,
    p.kn_actual_any_genuine_Kerr_Newman_match_reads_its_mass_on_the_true_original_rest_end H α θ m,
    Or.inl ⟨rfl,p,θ,m,p.actual_axial_cut_signed_integral_recovers_published_Ma,
      kn_actual_same_root_pays_published_end_degeneracy p,rfl,rfl,rfl⟩⟩

end
end EMClassification.KNParameters
#print axioms EMClassification.KNParameters.kn_actual_a_true_match_with_the_original_oriented_charge_pair_completes_the_full_public_single_branch
