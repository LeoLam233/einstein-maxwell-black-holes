import C30RSeatEndsARealOpenSetOfSmoothMaterialEventsInAnUnchangedOriginalClockRoomGivesARealOpenSourceForTheNativeFourCoordinateChangeOfTheUncutPowerComparison
import C30RSeatEndsTheOriginalPositiveNormalPowerWindowOwnsOneRealRegularFourTensorAndItsOwnInvertibleTimeAndOrbitChartOnTheEntireUncutMaterialGerm
import C30RSeatEndsTheMaterialAxesOfAnyUntouchedPositiveGravityRatioPointKeepTheirStrictOriginalSignsAndFullRegularityOnOneActualOpenFourDimensionalReceivingRoomR3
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

/-- This predicate includes the native four-tensor equality on a
whole open germ, for every original canonical parameter. -/
def OneTrueRetainedPowerWindowHasItsNativeOriginalTimeAndOrbitFrame
 (N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
 (X:E→M)(time:E→ℝ)(q:E→Q)(z:E)(ε:ℝ)(written:ℝ→E→Matrix Ix4 Ix4 ℝ):Prop:=
 letI:ChartedSpace SpaceModel Q:=H.actualOrbitChartedSpace
 PhysicalRegularAt X z ∧ ∀p:Q,q z∈(extChartAt CutModel p).source→
 let F:=fun w:E=>actualAxisRepack.symm (time w,extChartAt CutModel p (q w))
 (∃U:Set E,IsOpen U ∧ z∈U ∧ ContDiffOn ℝ ∞ F U) ∧ ContDiffAt ℝ ∞ F z ∧ IsUnit (actualChartJacobian F z).det ∧
 (∀w:E,actualAxisRepack (F w)=(time w,extChartAt CutModel p (q w))) ∧ X=ᶠ[𝓝 z](c30rSourceRoom N p)∘F ∧
 (∀s:ℝ,(fun w:E=>(actualChartJacobian F w).transpose*c30rGSharpFromOriginal N Qe p s (F w)*actualChartJacobian F w)
      =ᶠ[𝓝 z]restMassActualNativeSpacetimeTensorPull X (c30rGlobalSharpTensor Qe s)) ∧
 ∀s:ℝ,(fun w:E=>ε⁻¹^2 • restMassActualNativeSpacetimeTensorPull X (c30rGlobalSharpTensor Qe s) w)
       =ᶠ[𝓝 z]written s
theorem every_retained_orbit_on_either_mixed_end_has_its_own_invertible_native_spatial_and_time_coordinates_and_radius_gradient_for_the_actual_power_barrier_in_both_stationary_copies
 (N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)(e:OpenPartialHomeomorph Q (ℝ×C))(l:ℝ)
 {Z:Type*}[TopologicalSpace Z](mark:C≃ₜZ)(G:Ω×Z→M)(κ η:ℝ)(P:StationaryFlow C)
 (pc:Continuous (fun u:ℝ×C=>P.eval u.1 u.2))
 (flight:∀r∈Ioo (0:ℝ) η,∀t y,(r*Real.exp (κ*t),r*Real.exp (-(κ*t)))∈truePositiveNormalSquare η→
    H.flow.eval t (G ((r,r),mark y))=G ((r*Real.exp (κ*t),r*Real.exp (-(κ*t))),mark (P.eval t y)))
 (event:∀s>l,∀y,(N.product (0,e.symm (s,y))).val=G ((Real.exp (-s),Real.exp (-s)),mark y))
 (B:∀k:Z,OriginalCountedPhysicalRindlerPatch H G κ k) (other:C→Set C)(room:C→Set Ω)(jet:C→Set Ω→ℝ→ℝ→Prop)(bp p:ℝ):
 let a₀:=fun k:C=>mark.toOpenPartialHomeomorph.trans (B (mark k)).θ
 let raw:=fun (k:C)(s ε:ℝ)(v:Ω)=>actualRindlerShrunkFourTensor (B (mark k)).X Qe s ε (c30rTod5LiftArmScreen v) (actualTwoRatioRindlerShape 1 1 κ)
 ActualUniformClosedSwitchCoverWithItsTruePhysicalDomains a₀ other room (fun k:C=>((B (mark k)).O:Set E)) 1 1 κ η l
  (fun k K=>OriginalUntouchedPhysicalRetainedPositivePowerAt (raw k) K bp p originalClosedPowerAxisWindow) jet →
 ∃(F:Finset C)(δ m:ℝ),0<δ ∧ 0<m ∧ ∀(q:Q)(qe:q∈e.source)(O:Set Q)(oo:IsOpen O)(qo:q∈O)(T:ℝ),
 Real.exp (-(e q).1)<δ → ∃k∈F,
 let a:=mark.toOpenPartialHomeomorph.trans (B (mark k)).θ
 let r:=Real.exp (-(e q).1)
 let z₀:=originalClosedPowerAxisPoint 1
 let center:=a (e q).2
 let rad:=fun w:E=>r*axisRead 1 w
 let t:=axisRead (0:Ix4)
 let angle:=fun w:E=>center+r • (axisRead 2 w,axisRead 3 w)
 let label:=fun w:E=>P.eval (-t w) (a.symm (angle w))
 let orbit:=fun w:E=>e.symm (-Real.log (rad w),label w)
 let x:=fun w:E=>c30rTod5LiftArmScreen center+r • actualTwoRatioRindlerShape 1 1 κ w
 (∀s∈Icc (0:ℝ) 1,OriginalPositiveRetainedPowerReadAt (raw k s r center) bp p r m z₀) ∧
 OneTrueRetainedPowerWindowHasItsNativeOriginalTimeAndOrbitFrame N Qe
   ((H.flow.eval T)∘((B (mark k)).X∘x)) (fun w=>T+t w) orbit z₀ r (fun s=>raw k s r center) ∧
 orbit z₀=q ∧ HasFDerivAt (fun w:E=>T+t w) (axisRead 0) z₀ ∧ (∀w:E,HasFDerivAt rad (r • axisRead 1) w) ∧
 ∀ᶠ w in 𝓝 z₀,orbit w∈O ∧ orbit w∈e.source ∧ (e (orbit w))=(-Real.log (rad w),label w) ∧ (N.product (T+t w,orbit w)).val=H.flow.eval T ((B (mark k)).X (x w)) :=by
 classical
 intro a₀ raw uniform
 obtain ⟨F,δ,m,δp,mp,paid⟩:=the_actual_untouched_original_positive_end_at_every_deep_orbit_owns_a_physical_receiver_for_the_same_true_radius_two_sided_graph_prices_and_native_open_normal_domain e a₀ other room (fun k:C=>((B (mark k)).O:Set E)) 1 1 κ η l bp p raw jet uniform
 refine ⟨F,δ,m,δp,mp,?_⟩
 intro q qe O oo qo T hr
 obtain ⟨k,kf,near,_,inside,rpos,rgauss,late,price⟩:=paid q qe hr
 refine ⟨k,kf,?_⟩
 intro a r z₀ center rad t angle label orbit x
 refine ⟨price,?_⟩
 have act:=each_genuine_retained_orbit_point_on_either_mixed_end_has_its_actual_unmodified_spacetime_writer_on_an_open_germ_inside_that_same_retained_region_and_at_the_literal_original_time N e q qe l late O oo qo T mark G κ η P pc flight event (mark k) (B (mark k)) near rpos.2 inside
 obtain ⟨_,_,_,_,_,_,read,_,dr⟩:=the_very_same_retained_original_orbit_point_and_its_real_stationary_clock_own_an_open_power_ratio_germ_preserving_the_actual_material_branch_and_scaled_radial_price e q qe l late P pc a near O oo qo T 1
 have regular:= the_actual_positive_radius_center_of_the_two_material_normal_ratios_has_an_open_germ_on_which_the_original_physical_spacetime_writer_is_regular_and_belongs_to_the_same_exterior (H:=H) (B (mark k)).X (B (mark k)).O (1:ℝ) (1:ℝ) κ r center (by norm_num) (by norm_num) (Real.exp_pos _) (fun w hw a b=>⟨((B (mark k)).positive_room w hw a b).1,((B (mark k)).positive_room w hw a b).2.1⟩) inside
 have evt:((H.flow.eval T)∘((B (mark k)).X∘x))=ᶠ[𝓝 z₀](fun w:E=>(N.product ((fun w:E=>T+t w) w,orbit w)).val):=act.2.2.mono (fun w hw=>hw.2.symm)
 have dneg:(raw k (1:ℝ) r center z₀).det<0:=(price 1 ⟨by norm_num,le_rfl⟩).1
 letI:ChartedSpace SpaceModel Q:=H.actualOrbitChartedSpace
 have gp:= the_negative_determinant_and_two_positive_physical_normal_axes_of_the_uncut_window_produce_its_actual_invertible_time_and_orbit_chart_and_the_exact_four_tensor_in_every_genuine_old_room N Qe (B (mark k)).X (1:ℝ) (1:ℝ) κ r T (c30rTod5LiftArmScreen center) z₀ 1 (fun w:E=>T+t w) orbit
 let all:=fun (p:Q) (hp:orbit z₀∈(extChartAt CutModel p).source)=>gp p regular dneg evt hp
 have atq:orbit z₀∈(extChartAt CutModel (orbit z₀)).source:=(mem_extChartAt_source _)
 have dx:ContDiff ℝ ∞ x:=(contDiff_const (c:=c30rTod5LiftArmScreen center)).add ((contDiff_const (c:=r)).smul (both_material_normal_ratios_and_the_genuine_receiving_angle_are_smooth_in_the_same_rescaled_rindler_room (1:ℝ) (1:ℝ) κ).1)
 have ds:ContMDiff STModel STModel ∞ (H.flow.eval T):=H.flow_smooth.comp (contMDiff_const.prodMk contMDiff_id)
 have sm:∀ᶠ w in 𝓝 z₀,ContMDiffAt STModel STModel ∞ ((H.flow.eval T)∘((B (mark k)).X∘x)) w:=by
   filter_upwards [regular] with w hw
   exact (ds _).comp w (hw.1.1.comp w dx.contDiffAt.contMDiffAt)
 refine ⟨⟨(all _ atq).1,?_⟩,act.1,act.2.1,dr,?_⟩
 · intro p hp
   obtain ⟨U,uo,uz,uf,_⟩:=a_genuine_neighbourhood_of_smooth_original_retained_spacetime_events_in_the_same_clock_product_has_an_actual_open_spatial_and_time_change_of_class_C_infinity_everywhere N ((H.flow.eval T)∘((B (mark k)).X∘x)) (fun w:E=>T+t w) orbit p z₀ sm evt hp
   exact ⟨⟨U,uo,uz,uf⟩,(all p hp).2⟩
 filter_upwards [read,act.2.2] with w orig flight
 exact ⟨flight.1,orig.2.2.2.2.2.1,orig.2.2.2.2.2.2,flight.2⟩

theorem every_retained_orbit_on_the_actual_ordinary_positive_end_has_its_own_invertible_native_spatial_and_time_coordinates_on_its_two_true_unequal_normal_axes_for_both_power_barriers
 (N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)(e:OpenPartialHomeomorph Q (ℝ×C))(l:ℝ)
 [ChartedSpace Ω C](J₀:ℝ→ℝ×C→M)(κ σ η:ℝ)(kp:0<κ)(σg:σ^2=1)(P:StationaryFlow C)
 (pc:Continuous (fun u:ℝ×C=>P.eval u.1 u.2))
 (flight:∀r∈Ioo (0:ℝ) η,∀v:ℝ×C,∀t:ℝ,H.flow.eval t (J₀ r v)=J₀ r (v.1+σ*t,P.eval (σ*t) v.2))
 (event:∀s>l,∀y,(N.product (0,e.symm (s,y))).val=J₀ ((κ/2)*Real.exp (-s)^2) (-((2*s-Real.log (κ/2))/(2*κ)),y))
 (T₀:ℝ)(B:∀k:C,ActualNativeGaussianFermiWriter H J₀ κ T₀ k) (other:C→Set C)(room:C→Set Ω)(jet:C→Set Ω→ℝ→ℝ→Prop)(bp p:ℝ):
 let a₀:=fun k:C=>chartAt Ω k
 let raw:=fun (k:C)(s ε:ℝ)(v:Ω)=>actualRindlerShrunkFourTensor (actualArmSpacetimeRead J₀ κ k) Qe s ε (c30rTod5LiftArmScreen v) (actualTwoRatioRindlerShape (Real.sqrt (κ/2)) (Real.sqrt (κ/2))⁻¹ κ)
 ActualUniformClosedSwitchCoverWithItsTruePhysicalDomains a₀ other room (fun k:C=>((B k).O:Set E)) (Real.sqrt (κ/2)) (Real.sqrt (κ/2))⁻¹ κ η l
  (fun k K=>OriginalUntouchedPhysicalRetainedPositivePowerAt (raw k) K bp p originalClosedPowerAxisWindow) jet →
 ∃(F:Finset C)(δ m:ℝ),0<δ ∧ 0<m ∧ ∀(q:Q)(qe:q∈e.source)(O:Set Q)(oo:IsOpen O)(qo:q∈O)(T:ℝ),
 Real.exp (-(e q).1)<δ → ∃k∈F,
 let a:=chartAt Ω k
 let r₀:=Real.exp (-(e q).1)
 let z₀:=originalClosedPowerAxisPoint 1
 let center:=a (e q).2
 let μ:=Real.sqrt (κ/2)
 let r:=fun w:E=>r₀*axisRead 1 w
 let t:=axisRead (0:Ix4)
 let ang:=fun w:E=>center+r₀ • (axisRead 2 w,axisRead 3 w)
 let u:=fun w:E=>P.eval (-t w) (a.symm (ang w))
 let orbit:=fun w:E=>e.symm (-Real.log (r w),u w)
 let x:=fun w:E=>c30rTod5LiftArmScreen center+r₀ • actualTwoRatioRindlerShape μ μ⁻¹ κ w
 (∀s∈Icc (0:ℝ) 1,OriginalPositiveRetainedPowerReadAt (raw k s r₀ center) bp p r₀ m z₀) ∧
 OneTrueRetainedPowerWindowHasItsNativeOriginalTimeAndOrbitFrame N Qe
   ((H.flow.eval T)∘(actualArmSpacetimeRead J₀ κ k∘x)) (fun w=>T+σ*t w) orbit z₀ r₀ (fun s=>raw k s r₀ center) ∧
 orbit z₀=q ∧ HasFDerivAt (fun w:E=>T+σ*t w) (σ • axisRead 0) z₀ ∧ (∀w:E,HasFDerivAt r (r₀ • axisRead 1) w) ∧
 ∀ᶠ w in 𝓝 z₀,orbit w∈O ∧ orbit w∈e.source ∧ (e (orbit w))=(-Real.log (r w),u w) ∧ (N.product (T+σ*t w,orbit w)).val=H.flow.eval T (actualArmSpacetimeRead J₀ κ k (x w)) :=by
 classical
 intro a₀ raw uniform
 obtain ⟨F,δ,m,δp,mp,paid⟩:=the_actual_untouched_original_positive_end_at_every_deep_orbit_owns_a_physical_receiver_for_the_same_true_radius_two_sided_graph_prices_and_native_open_normal_domain e a₀ other room (fun k:C=>((B k).O:Set E)) (Real.sqrt (κ/2)) (Real.sqrt (κ/2))⁻¹ κ η l bp p raw jet uniform
 refine ⟨F,δ,m,δp,mp,?_⟩
 intro q qe O oo qo T hr
 obtain ⟨k,kf,near,_,inside,rpos,rgauss,late,price⟩:=paid q qe hr
 refine ⟨k,kf,?_⟩
 intro a r₀ z₀ center μ r t ang u orbit x
 refine ⟨price,?_⟩
 have act:=each_genuine_retained_orbit_point_on_the_original_ordinary_end_has_its_actual_unmodified_unequal_ratio_spacetime_writer_on_an_open_germ_inside_that_same_retained_region_with_its_own_original_oriented_time N e q qe l late O oo qo T k J₀ κ σ η kp σg P pc flight event near rgauss
 obtain ⟨_,_,_,_,_,_,read,_,dr⟩:=the_very_same_retained_original_orbit_point_and_its_real_stationary_clock_own_an_open_power_ratio_germ_preserving_the_actual_material_branch_and_scaled_radial_price e q qe l late P pc a near O oo qo T σ
 have regular:= the_actual_positive_radius_center_of_the_two_material_normal_ratios_has_an_open_germ_on_which_the_original_physical_spacetime_writer_is_regular_and_belongs_to_the_same_exterior (H:=H) (actualArmSpacetimeRead J₀ κ k) (B k).O μ μ⁻¹ κ r₀ center (Real.sqrt_pos.2 (half_pos kp)) (inv_pos.2 (Real.sqrt_pos.2 (half_pos kp))) (Real.exp_pos _) (fun w hw a b=>⟨((B k).raw w hw a b).1,((B k).raw w hw a b).2.1⟩) inside
 have evt:((H.flow.eval T)∘((actualArmSpacetimeRead J₀ κ k)∘x))=ᶠ[𝓝 z₀](fun w:E=>(N.product ((fun w:E=>T+σ*t w) w,orbit w)).val):=act.2.2.mono (fun w hw=>hw.2.symm)
 have dneg:(raw k (1:ℝ) r₀ center z₀).det<0:=(price 1 ⟨by norm_num,le_rfl⟩).1
 letI:ChartedSpace SpaceModel Q:=H.actualOrbitChartedSpace
 have gp:= the_negative_determinant_and_two_positive_physical_normal_axes_of_the_uncut_window_produce_its_actual_invertible_time_and_orbit_chart_and_the_exact_four_tensor_in_every_genuine_old_room N Qe (actualArmSpacetimeRead J₀ κ k) μ μ⁻¹ κ r₀ T (c30rTod5LiftArmScreen center) z₀ 1 (fun w:E=>T+σ*t w) orbit
 let all:=fun (p:Q) (hp:orbit z₀∈(extChartAt CutModel p).source)=>gp p regular dneg evt hp
 have atq:orbit z₀∈(extChartAt CutModel (orbit z₀)).source:=(mem_extChartAt_source _)
 have dx:ContDiff ℝ ∞ x:=(contDiff_const (c:=c30rTod5LiftArmScreen center)).add ((contDiff_const (c:=r₀)).smul (both_material_normal_ratios_and_the_genuine_receiving_angle_are_smooth_in_the_same_rescaled_rindler_room μ μ⁻¹ κ).1)
 have ds:ContMDiff STModel STModel ∞ (H.flow.eval T):=H.flow_smooth.comp (contMDiff_const.prodMk contMDiff_id)
 have sm:∀ᶠ w in 𝓝 z₀,ContMDiffAt STModel STModel ∞ ((H.flow.eval T)∘((actualArmSpacetimeRead J₀ κ k)∘x)) w:=by
   filter_upwards [regular] with w hw
   exact (ds _).comp w (hw.1.1.comp w dx.contDiffAt.contMDiffAt)
 refine ⟨⟨(all _ atq).1,?_⟩,act.1,act.2.1,dr,?_⟩
 · intro p hp
   obtain ⟨U,uo,uz,uf,_⟩:=a_genuine_neighbourhood_of_smooth_original_retained_spacetime_events_in_the_same_clock_product_has_an_actual_open_spatial_and_time_change_of_class_C_infinity_everywhere N ((H.flow.eval T)∘((actualArmSpacetimeRead J₀ κ k)∘x)) (fun w:E=>T+σ*t w) orbit p z₀ sm evt hp
   exact ⟨⟨U,uo,uz,uf⟩,(all p hp).2⟩
 filter_upwards [read,act.2.2] with w orig flight
 exact ⟨flight.1,orig.2.2.2.2.2.1,orig.2.2.2.2.2.2,flight.2⟩

end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.every_retained_orbit_on_either_mixed_end_has_its_own_invertible_native_spatial_and_time_coordinates_and_radius_gradient_for_the_actual_power_barrier_in_both_stationary_copies
#print axioms EMClassification.C30RSeatEnds.every_retained_orbit_on_the_actual_ordinary_positive_end_has_its_own_invertible_native_spatial_and_time_coordinates_on_its_two_true_unequal_normal_axes_for_both_power_barriers
