import C30RSeatEndsTheConformalPositiveGravityReceivingGermOfTheActualInstalledSwitchRetainsItsTwoTruePhysicalEndpointsItsOwnCutoffAndSymmetryOnTheSignedDoubleR2
import C30RSeatEndsTheLiteralCutoffOfTheInstalledRadialDoubleInBothGenuinePagesHasOneFixedRatioProfileAndAnActualUniformFirstDerivativeIndependentOfTheLateCut
import C30RSeatEndsEachGenuineExtremeRimOfTheActualCofinalPhysicalDoubleSuppliesItsPreciseInstalledRawAndCanonicallyDeformedCapGermsAndCutoffIncludingBothEndsOfItsClosedRatioBandR3
import C30RTod5TheActualInnerAndOuterSwitchRadiiAreExactlyUnroundedOnBothPagesWithTheirTrueSignedRadialDerivativeR3
namespace EMClassification.C30RSeatEnds
open Set Filter Function Topology Tod4 Tod3.ChartCovariance Tod3.StationaryRicci
open scoped Topology
noncomputable section
set_option autoImplicit false
local notation "E" => SpaceTimeModel

/-- Both pages, including the two endpoints of the closed switch:
the cap's *actual smoothed radius* agrees on a four-dimensional open germ
with the original exp(-depth) radius, with precisely the same gap. -/
theorem the_two_closed_ends_of_the_actual_original_inner_switch_keep_the_true_unrounded_radius_on_an_open_neighborhood_in_their_own_cutoff_coordinates
 (ε g side:ℝ)(ep:0<ε)(gp:0<g)(ss:|side|=1)(z:E)
 (lo:1/2≤axisRead 1 z)(hi:axisRead 1 z≤1):
 let u:=fun w:E=>side*g*ε*(axisRead 1 w-1/4)
 (fun w=>c30rTod5PhysicalSignedEndRadius ε (u w/g))=ᶠ[𝓝 z](fun w=>ε*(axisRead 1 w)):=by
 intro u
 have low:(1:ℝ)/4<axisRead 1 z:=by linarith
 have mag(w:E)(hw:(1:ℝ)/4<axisRead 1 w):|u w|=g*ε*(axisRead 1 w-1/4):=by
   simp only [u,abs_mul,ss,one_mul,abs_of_pos gp,abs_of_pos ep,abs_of_pos (sub_pos.mpr hw)]
 have ge:g*(ε/4)≤|u z|:=by rw [mag z low]; nlinarith only [mul_nonneg (mul_nonneg gp.le ep.le) (show 0≤axisRead 1 z-1/2 by linarith)]
 have le:|u z|≤g*(3*ε/4):=by rw [mag z low]; nlinarith only [mul_nonneg (mul_nonneg gp.le ep.le) (show 0≤1-axisRead 1 z by linarith)]
 have near: (c30rTod5NativeSignedRoundedRadius false ε g)=ᶠ[𝓝 (u z)]c30rTod5NativeSignedAffineRadius false ε g:=
   (c30rTod5_the_true_physical_switch_on_either_page_reads_the_unrounded_native_radius_and_its_actual_signed_derivative false ε g (u z) ep gp ge le).2.2.2.1
 have uc:Continuous u:=continuous_const.mul ((axisRead 1).continuous.sub continuous_const)
 filter_upwards [uc.continuousAt.tendsto.eventually near,(axisRead 1).continuous.continuousAt (lt_mem_nhds low)] with w hw ha
 change (1:ℝ)/4<axisRead 1 w at ha
 change c30rTod5PhysicalSignedEndRadius ε (u w/g)=ε/4+|u w|/g at hw
 rw [hw,mag w ha];field_simp [gp.ne'];ring
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_two_closed_ends_of_the_actual_original_inner_switch_keep_the_true_unrounded_radius_on_an_open_neighborhood_in_their_own_cutoff_coordinates
