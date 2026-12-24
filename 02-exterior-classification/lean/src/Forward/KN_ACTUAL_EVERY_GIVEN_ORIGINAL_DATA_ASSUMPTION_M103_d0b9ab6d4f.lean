import TOD2_FORWARD_KN_ACTUAL_THE_ORIGINAL_CORNER_CHAMBER_HAS_SMOOTH_SINGLE_SIDED_EXTENSION_OF_ITS_OWN_PHYSICAL_ERNST_DENOMINATOR_CHARGES_AND_INVERSE_GAUSS_MASS_ON_ONE_GENUINE_NEIGHBORHOOD_M103
import TOD6_OTHER_END_ACTUAL_EVERY_GIVEN_RAW_SELECTED_CORNER_ROOM_APPROACHES_ITS_OWN_CENTER_ON_BOTH_GENUINE_ORDINARY_HORIZONS_AND_THE_SAME_ORIGINAL_STATIONARY_SQUARE_IS_NONNEGATIVE_AT_THAT_CENTER_R4
namespace EMClassification.Tod3.Recovery
open Set Filter Function Tod4 RestHarmonic
open scoped Topology ContDiff Manifold
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4300000
variable {M S:Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M] [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
local notation "E" => SpaceTimeModel

variable [MeasurableSpace M] [BorelSpace M]
theorem kn_actual_each_original_physical_bifurcation_side_from_the_same_raw_input_and_its_own_corner_room_has_smooth_true_Ernst_denominator_charge_quotient_and_mass_reciprocal_without_a_boundary_sign_or_value_register
    (H:ClassificationInput (M:=M) (S:=S)) {τ:ℝ} (A:RestActualOriginalPhysicalEndReceipt H τ)
    {p:M} (D:H.OriginalOneSideCornerJetBox p) (c:ℂ):
    let χ:=extChartAt STModel p
    let α:=A.a⁻¹
    let f:=fun z:E=> -(α^2*H.g (χ.symm z) (H.T (χ.symm z)) (H.T (χ.symm z)))
    ∃(side:Set M) (V:Set E) (U Q:E→ℂ),IsOpen side ∧ p∈closure side ∧ side⊆H.outside ∧
      (∀ᶠ q in 𝓝 p,q∈side ↔ D.lip ((D.sameBoxOriginalWrittenToPhysical.symm q).1.1:SpaceModel)<
        (D.sameBoxOriginalWrittenToPhysical.symm q).1.2 ∧ q∈H.outside) ∧
      IsOpen V ∧ χ p∈V ∧ V⊆χ.target ∧ (∀z∈V,1/4<(U z).re ∧ (1/2:ℝ)<1-f z) ∧
      ContDiffOn ℝ ∞ U V ∧ ContDiffOn ℝ ∞ Q V ∧ ContDiffOn ℝ ∞ (fun z=>Q z/U z) V ∧
      ContDiffOn ℝ ∞ (fun z=>2*Complex.normSq (U z)/(1-f z)) V ∧
      ∀z∈V∩χ.symm ⁻¹' side,U z=(1-knActualRawPhysicalMarkedErnst H A (χ.symm z))/2 ∧
        Q z=c*knActualOriginalCoulombPotentialAt H A (χ.symm z):=by
  exact kn_actual_a_genuine_selected_bifurcation_chamber_returns_smooth_representatives_of_its_own_actual_projective_denominator_phased_charge_quotient_and_inverse_Gauss_mass_agreeing_on_its_single_physical_side H A D
    D.the_center_of_every_original_corner_room_is_in_the_closure_of_each_true_ordinary_horizon_and_its_original_stationary_square_is_nonnegative_without_selecting_a_second_corner_room.2.2 c
end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_each_original_physical_bifurcation_side_from_the_same_raw_input_and_its_own_corner_room_has_smooth_true_Ernst_denominator_charge_quotient_and_mass_reciprocal_without_a_boundary_sign_or_value_register
