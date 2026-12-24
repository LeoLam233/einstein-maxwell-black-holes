import C30RSeatEndsAtEveryUntouchedOriginalPositiveGravityOrbitPointOneUniformMaterialReceiverPaysTheTwoActualCurvatureSignsAtThePointsOwnUnitRadiusAndMakesItsFullFourRoomAvailableR3
import C30RSeatEndsTheOriginalRetainedPhysicalPointOfEitherMixedWedgeHasItsOwnOpenUncutFermiRoomAtItsActualRadiusAndEveryTimeWithTheGenuineMarkedOrbitAndStationaryFirstRowR2
import C30RSeatEndsTheOriginalRetainedPhysicalPointOfEveryPositiveOrdinaryEndHasItsOwnOpenTwoUnequalRatioPowerRoomAtTheUncutMaterialRadiusAndTheLiteralSignedStationaryFirstRowR2
import C30RSeatEndsEveryPointActuallyRetainedInTheUnchangedOldEndHasItsOwnUnitRatioPowerBarrierWindowAndAnOpenGermInsideTheSameRetainedMaterialRoomWithTheOriginalTimeRowR2
import C30RSeatEndsTheActualPositiveOrdinaryClosedSwitchHasItsTrueGaussianSpacetimeReadingOnAnOpenFourGermAtBothEndpointsInTheTwoUnequalRatiosAndBothPhysicalTimeOrientationsR2
import C30RSeatEndsThePositiveRatioBlowupInTheSameActualSignedMixedSwitchReadsItsOriginalPhysicalFourEventWithTheMovingAngleAndEveryGlobalStationaryTranslateR2
namespace EMClassification.C30RSeatEnds
open Tod3.StationaryTransform
open Set Filter Function Topology ContinuousLinearMap Tod4 Tod3.RestHarmonic Tod3.StationaryRicci Tod3.ChartCovariance
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false
local notation "Ω" => (ℝ×ℝ)
local notation "E" => SpaceTimeModel
variable {M S C:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][TopologicalSpace C]
variable {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}
local notation "Q" => (C30RBase H)
theorem the_actual_positive_radius_center_of_the_two_material_normal_ratios_has_an_open_germ_on_which_the_original_physical_spacetime_writer_is_regular_and_belongs_to_the_same_exterior
 (X:E→M)(O:TopologicalSpace.Opens E)(μ ν κ r:ℝ)(center:Ω)
 (pμ:0<μ)(pν:0<ν)(pr:0<r)
 (physical:∀x∈O,0<x 0→0<x 1→PhysicalRegularAt X x ∧ X x∈H.outside):
 let z:=originalClosedPowerAxisPoint 1
 let x:=fun w:E=>c30rTod5LiftArmScreen center+r • actualTwoRatioRindlerShape μ ν κ w
 x z∈O→∀ᶠ w in 𝓝 z,PhysicalRegularAt X (x w) ∧ X (x w)∈H.outside:=by
 intro z x own
 have reg:Continuous x:=(continuous_const (y:=c30rTod5LiftArmScreen center)).add ((continuous_const (y:=r)).smul (both_material_normal_ratios_and_the_genuine_receiving_angle_are_smooth_in_the_same_rescaled_rindler_room μ ν κ).1.continuous)
 obtain ⟨a₀,a₁,a₂⟩:=the_genuine_closed_power_axis_is_a_fixed_compact_window_in_the_actual_physical_four_ratio_coordinates.2.2 (1:ℝ)
 have at0:x z 0=r*μ:=by
   simp [x,z,actualTwoRatioRindlerShape,c30rTod5LiftArmScreen,axisRead,eAxis,originalClosedPowerAxisPoint,PiLp.smul_apply,smul_eq_mul]
 have at1:x z 1=r*ν:=by
   simp [x,z,actualTwoRatioRindlerShape,c30rTod5LiftArmScreen,axisRead,eAxis,originalClosedPowerAxisPoint,PiLp.smul_apply,smul_eq_mul]
 have ins:∀ᶠ w in 𝓝 z,x w∈O:=reg.continuousAt.eventually (O.isOpen.mem_nhds own)
 have pos0:∀ᶠ w in 𝓝 z,0<x w 0:=((axisRead 0).continuous.comp reg).continuousAt.eventually
   (Ioi_mem_nhds (show 0<x z 0 from at0.symm ▸ mul_pos pr pμ))
 have pos1:∀ᶠ w in 𝓝 z,0<x w 1:=((axisRead 1).continuous.comp reg).continuousAt.eventually
   (Ioi_mem_nhds (show 0<x z 1 from at1.symm ▸ mul_pos pr pν))
 filter_upwards [ins,pos0,pos1] with w hx hp hq
 exact physical (x w) hx hp hq

end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_actual_positive_radius_center_of_the_two_material_normal_ratios_has_an_open_germ_on_which_the_original_physical_spacetime_writer_is_regular_and_belongs_to_the_same_exterior
