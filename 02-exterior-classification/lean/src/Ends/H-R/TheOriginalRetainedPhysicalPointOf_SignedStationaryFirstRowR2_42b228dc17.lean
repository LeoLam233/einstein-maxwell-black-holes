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
theorem each_genuine_retained_orbit_point_on_the_original_ordinary_end_has_its_actual_unmodified_unequal_ratio_spacetime_writer_on_an_open_germ_inside_that_same_retained_region_with_its_own_original_oriented_time
 (N:RestActualOriginalPhysicalEndReceipt H τ)(e:OpenPartialHomeomorph Q (ℝ×C))(q:Q)(qe:q∈e.source)(l:ℝ)(late:l<(e q).1)
 (O:Set Q)(oo:IsOpen O)(qo:q∈O)(T:ℝ)
 [ChartedSpace Ω C](k:C)(J₀:ℝ→ℝ×C→M)(κ σ η:ℝ)(kp:0<κ)(σg:σ^2=1)(P:StationaryFlow C)
 (pc:Continuous (fun u:ℝ×C=>P.eval u.1 u.2))
 (flight:∀r∈Ioo (0:ℝ) η,∀v:ℝ×C,∀t:ℝ,H.flow.eval t (J₀ r v)=J₀ r (v.1+σ*t,P.eval (σ*t) v.2))
 (event:∀s>l,∀y,(N.product (0,e.symm (s,y))).val=J₀ ((κ/2)*Real.exp (-s)^2) (-((2*s-Real.log (κ/2))/(2*κ)),y)):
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
 (e q).2∈a.source→(κ/2)*r₀^2<η→
 orbit z₀=q ∧ HasFDerivAt (fun w:E=>T+σ*t w) (σ • axisRead 0) z₀ ∧
 ∀ᶠ w in 𝓝 z₀,orbit w∈O ∧ (N.product (T+σ*t w,orbit w)).val=H.flow.eval T (actualArmSpacetimeRead J₀ κ k (x w)):=by
 intro a r₀ z₀ center μ r t ang u orbit x src small
 obtain ⟨rp,_,rr,_,point,_,loc,ct,_⟩:=the_very_same_retained_original_orbit_point_and_its_real_stationary_clock_own_an_open_power_ratio_germ_preserving_the_actual_material_branch_and_scaled_radial_price e q qe l late P pc a src O oo qo T σ
 change r z₀ = r₀ at rr
 have rc:Continuous r:=(continuous_const (y:=r₀)).mul (axisRead 1).continuous
 have sc:Continuous (fun w:E=>(κ/2)*(r w)^2):=continuous_const.mul (rc.pow 2)
 have sr:(κ/2)*(r z₀)^2<η:=by rw [rr];exact small
 refine ⟨point,ct z₀,?_⟩
 filter_upwards [loc,sc.continuousAt (gt_mem_nhds sr)] with w hw sm
 have pr:0<r w:=hw.1
 have ld:l < -Real.log (r w):=hw.2.1
 have az:ang w∈a.target:=hw.2.2.1
 refine ⟨hw.2.2.2.2.1,?_⟩
 have twice:σ*(σ*t w)=t w:=by linear_combination (t w)*σg
 have y:P.eval (σ*(σ*t w)) (u w)=(chartAt Ω k).symm (ang w):=by
   rw [twice];dsimp only [u];rw [←P.add,add_neg_cancel,P.zero]
 have ys:P.eval (σ*(σ*t w)) (u w)∈(chartAt Ω k).source:=by rw [y];exact (chartAt Ω k).map_target az
 have read₀:=(c30rTod5_the_ordinary_positive_terminal_uses_its_actual_two_fixed_normal_ratios_at_every_original_clock_value N e J₀ P κ kp σ l η flight event k (r w) pr sm ld (σ*t w) (u w) ys).2.2
 let b:=c30rTod5CanonicalTravelSlots.symm ((r w*μ)*Real.exp (κ*(σ*(σ*t w))),(r w*μ⁻¹)*Real.exp (-(κ*(σ*(σ*t w)))),(chartAt Ω k) (P.eval (σ*(σ*t w)) (u w)))
 have bval:b=x w:=by
   dsimp only [b];rw [y,(chartAt Ω k).right_inv az,twice]
   apply c30rTod5CanonicalTravelSlots.injective
   rw [c30rTod5CanonicalTravelSlots.apply_symm_apply]
   apply Prod.ext
   · change _=(x w) 0;simp [x,r,t,actualTwoRatioRindlerShape,c30rTod5LiftArmScreen,eAxis,axisRead] <;>ring
   apply Prod.ext
   · change _=(x w) 1;simp [x,r,t,actualTwoRatioRindlerShape,c30rTod5LiftArmScreen,eAxis,axisRead] <;>ring
   change ang w=((x w) 2,(x w) 3)
   apply Prod.ext <;>simp [x,ang,actualTwoRatioRindlerShape,c30rTod5LiftArmScreen,eAxis,axisRead]
 change (N.product (σ*t w,orbit w)).val=actualArmSpacetimeRead J₀ κ k b at read₀
 rw [bval] at read₀
 rw [←read₀,N.flow (T+σ*t w) (orbit w),N.flow (σ*t w) (orbit w),H.flow.add]
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.each_genuine_retained_orbit_point_on_the_original_ordinary_end_has_its_actual_unmodified_unequal_ratio_spacetime_writer_on_an_open_germ_inside_that_same_retained_region_with_its_own_original_oriented_time
