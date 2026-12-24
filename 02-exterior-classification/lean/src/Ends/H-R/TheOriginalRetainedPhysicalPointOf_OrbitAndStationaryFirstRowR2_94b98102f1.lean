import C30RSeatEndsEveryPointActuallyRetainedInTheUnchangedOldEndHasItsOwnUnitRatioPowerBarrierWindowAndAnOpenGermInsideTheSameRetainedMaterialRoomWithTheOriginalTimeRowR2
import C30RSeatEndsTheActualPositiveOrdinaryClosedSwitchHasItsTrueGaussianSpacetimeReadingOnAnOpenFourGermAtBothEndpointsInTheTwoUnequalRatiosAndBothPhysicalTimeOrientationsR2
import C30RSeatEndsThePositiveRatioBlowupInTheSameActualSignedMixedSwitchReadsItsOriginalPhysicalFourEventWithTheMovingAngleAndEveryGlobalStationaryTranslateR2
namespace EMClassification.C30RSeatEnds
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
theorem each_genuine_retained_orbit_point_on_either_mixed_end_has_its_actual_unmodified_spacetime_writer_on_an_open_germ_inside_that_same_retained_region_and_at_the_literal_original_time
 (N:RestActualOriginalPhysicalEndReceipt H τ)(e:OpenPartialHomeomorph Q (ℝ×C))(q:Q)(qe:q∈e.source)(l:ℝ)(late:l<(e q).1)
 (O:Set Q)(oo:IsOpen O)(qo:q∈O)(T:ℝ)
 {Z:Type*}[TopologicalSpace Z](mark:C≃ₜZ)(G:Ω×Z→M)(κ η:ℝ)(P:StationaryFlow C)
 (pc:Continuous (fun u:ℝ×C=>P.eval u.1 u.2))
 (flight:∀r∈Ioo (0:ℝ) η,∀t y,(r*Real.exp (κ*t),r*Real.exp (-(κ*t)))∈truePositiveNormalSquare η→
    H.flow.eval t (G ((r,r),mark y))=G ((r*Real.exp (κ*t),r*Real.exp (-(κ*t))),mark (P.eval t y)))
 (event:∀s>l,∀y,(N.product (0,e.symm (s,y))).val=G ((Real.exp (-s),Real.exp (-s)),mark y))
 (k:Z)(B:OriginalCountedPhysicalRindlerPatch H G κ k):
 let a:=mark.toOpenPartialHomeomorph.trans B.θ
 let r:=Real.exp (-(e q).1)
 let z₀:=originalClosedPowerAxisPoint 1
 let center:=a (e q).2
 let rad:=fun w:E=>r*axisRead 1 w
 let t:=axisRead (0:Ix4)
 let angle:=fun w:E=>center+r • (axisRead 2 w,axisRead 3 w)
 let label:=fun w:E=>P.eval (-t w) (a.symm (angle w))
 let orbit:=fun w:E=>e.symm (-Real.log (rad w),label w)
 let x:=fun w:E=>c30rTod5LiftArmScreen center+r • actualTwoRatioRindlerShape 1 1 κ w
 (e q).2 ∈ a.source → (r < η) → x z₀ ∈ B.O →
 orbit z₀=q ∧ HasFDerivAt (fun w:E=>T+t w) (axisRead 0) z₀ ∧
 ∀ᶠ w in 𝓝 z₀,orbit w∈O ∧ (N.product (T+t w,orbit w)).val=H.flow.eval T (B.X (x w)):=by
 intro a r z₀ center rad t angle label orbit x src small room
 obtain ⟨rp,_,rad₀,_,point,_,loc,_,_⟩:=the_very_same_retained_original_orbit_point_and_its_real_stationary_clock_own_an_open_power_ratio_germ_preserving_the_actual_material_branch_and_scaled_radial_price e q qe l late P pc a src O oo qo T 1
 change rad z₀ = r at rad₀
 have tc:Continuous t:=t.continuous
 have rc:Continuous rad:=(continuous_const (y:=r)).mul (axisRead 1).continuous
 have xc:Continuous x:=continuous_const.add ((continuous_const (y:=r)).smul (both_material_normal_ratios_and_the_genuine_receiving_angle_are_smooth_in_the_same_rescaled_rindler_room 1 1 κ).1.continuous)
 let ab:=fun w:E=>(rad w*Real.exp (κ*t w),rad w*Real.exp (-(κ*t w)))
 have ac:Continuous ab:=(rc.mul (Real.continuous_exp.comp (continuous_const.mul tc))).prodMk (rc.mul (Real.continuous_exp.comp ((continuous_const.mul tc).neg)))
 have zt:t z₀=0:=(the_genuine_closed_power_axis_is_a_fixed_compact_window_in_the_actual_physical_four_ratio_coordinates.2.2 1).1
 have go:ab z₀∈truePositiveNormalSquare η:=by change (rad z₀*Real.exp (κ*t z₀),rad z₀*Real.exp (-(κ*t z₀)))∈_; rw [zt,rad₀];simpa [truePositiveNormalSquare] using (show r∈Ioo (0:ℝ) η ∧ r∈Ioo (0:ℝ) η from ⟨⟨rp,small⟩,⟨rp,small⟩⟩)
 have sm:rad z₀<η:=rad₀.symm ▸ small
 refine ⟨point,t.hasFDerivAt.const_add T,?_⟩
 have sw:IsOpen (truePositiveNormalSquare η):=isOpen_Ioo.prod isOpen_Ioo
 filter_upwards [loc,rc.continuousAt (gt_mem_nhds sm),ac.continuousAt (sw.mem_nhds go),xc.continuousAt (B.O.isOpen.mem_nhds room)] with w hw rs wedge inside
 have hp:0<rad w:=hw.1
 have deep:l < -Real.log (rad w):=hw.2.1
 have angular:angle w∈B.θ.target:=hw.2.2.1.1
 refine ⟨hw.2.2.2.2.1,?_⟩
 have zoom:(x w) 0=rad w*Real.exp (κ*t w) ∧ (x w) 1=rad w*Real.exp (-(κ*t w)) ∧ ((x w) 2,(x w) 3)=angle w:=by
   dsimp only [x,rad,t,angle]
   constructor
   · simp [actualTwoRatioRindlerShape,c30rTod5LiftArmScreen,eAxis,axisRead] <;> ring
   constructor
   · simp [actualTwoRatioRindlerShape,c30rTod5LiftArmScreen,eAxis,axisRead] <;> ring
   · apply Prod.ext <;>simp [actualTwoRatioRindlerShape,c30rTod5LiftArmScreen,eAxis,axisRead]
 have current:mark (P.eval (t w) (label w))=B.θ.symm (angle w):=by dsimp only [label];rw [←P.add,add_neg_cancel,P.zero];exact mark.apply_symm_apply _
 have zero:(N.product (0,orbit w)).val=G ((rad w,rad w),mark (label w)):=by change (N.product (0,e.symm (-Real.log (rad w),label w))).val=_;rw [event _ deep,neg_neg,Real.exp_log hp]
 obtain ⟨_,_,phys,_,_⟩:=B.positive_room (x w) inside (zoom.1.symm ▸ mul_pos hp (Real.exp_pos _)) (zoom.2.1.symm ▸ mul_pos hp (Real.exp_pos _))
 rw [zoom.1,zoom.2.1,zoom.2.2] at phys
 rw [N.flow,H.flow.add,zero,flight _ ⟨hp,rs⟩ _ _ wedge,current,phys.symm]
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.each_genuine_retained_orbit_point_on_either_mixed_end_has_its_actual_unmodified_spacetime_writer_on_an_open_germ_inside_that_same_retained_region_and_at_the_literal_original_time
