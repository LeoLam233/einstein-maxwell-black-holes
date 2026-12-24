import C30RTod5TheActualOrdinaryPositiveGravityStationaryClockKeepsItsPreciseTwoNormalRatioAndItsOwnTrueBoostAtEveryRealTime
import C30RSeatEndsThePositiveRatioBlowupInTheSameActualSignedMixedSwitchReadsItsOriginalPhysicalFourEventWithTheMovingAngleAndEveryGlobalStationaryTranslateR2
import C30RTod5TheRealTwoAxisFlightReadsTheOldStationaryProductAsTheVerySameSignedRindlerTransitionOnAnOpenGerm
import C30RSeatEndsTheGenuineTwoUnequalRatioRindlerWriterHasBothOfItsExactNormalJacobianColumnsAndItsOriginalAngularColumnsThroughEveryActualRescaledTimeR2
namespace EMClassification.C30RSeatEnds
open Set Filter Function Topology ContinuousLinearMap Tod4 Tod3.RestHarmonic Tod3.StationaryRicci Tod3.ChartCovariance
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false
local notation "Ω" => (ℝ×ℝ)
local notation "E" => SpaceTimeModel
variable {M S I:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][Fintype I]{H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}
local notation "Q" => (C30RBase H)
variable {Y:I→Type*}[∀i,TopologicalSpace (Y i)]{J:I→Type*}

theorem the_same_ordinary_gaussian_positive_switch_reads_its_own_old_orbit_and_actual_spacetime_event_in_the_two_unequal_normal_units_on_a_full_neighborhood_for_any_common_time_translate
 (N:RestActualOriginalPhysicalEndReceipt H τ)(e:∀i,OpenPartialHomeomorph Q (ℝ×Y i))(c:I→ℝ)
 (p:I→OpenPartialHomeomorph ℝ ℝ)(θ:∀i,J i→OpenPartialHomeomorph (Y i) Ω){φ:I→ℝ→ℝ}
 (D:C30RTod5SamePhysicalCutRadius e c φ)(L:(ℝ×Ω)≃L[ℝ]SpaceModel)
 (A:ActualFillingOriginalInteriorAndTerminalCharts (D.radius∘(Subtype.val:c30rTod5SameOriginalCut e c→Q)) Q (Σ i,J i) Ω)
 (dom:∀j,(A.terminal j).source=Subtype.val ⁻¹' (c30rTod5PhysicalRimChart e p θ j).source)
 (read:∀j q,q∈(A.terminal j).source→((A.terminal j q).1.val,(A.terminal j q).2)=c30rTod5PhysicalRimChart e p θ j q.val)
 (j:Σ i,J i)(g:ℝ)(gp:0<g)(shape:∀s,(p j.1) s=g*(Real.exp (-s)-Real.exp (-(c j.1))))
 [ChartedSpace Ω (Y j.1)] (k:Y j.1)(J₀:ℝ→ℝ×Y j.1→M)(κ σ l η:ℝ)(kp:0<κ)(σg:σ^2=1)
 (P:StationaryFlow (Y j.1))(pc:Continuous (fun u:ℝ×Y j.1=>P.eval u.1 u.2))
 (flight:∀r∈Ioo (0:ℝ) η,∀v:ℝ×Y j.1,∀t:ℝ,H.flow.eval t (J₀ r v)=J₀ r (v.1+σ*t,P.eval (σ*t) v.2))
 (event:∀s>l,∀y,(N.product (0,(e j.1).symm (s,y))).val=J₀ ((κ/2)*Real.exp (-s)^2) (-((2*s-Real.log (κ/2))/(2*κ)),y))
 (center:Ω)(side T:ℝ)(signed:|side|=1)(z:E):
 let C:=A.closedWrittenDoubleCover.repackNative L
 let ε:=c30rTod5OriginalRatioScale false (c j.1)
 let μ:=Real.sqrt (κ/2)
 let r:=fun w:E=>ε*(axisRead 1 w)
 let t:=axisRead (0:Ix4)
 let a:=fun w:E=>center+ε • (axisRead 2 w,axisRead 3 w)
 let u:=fun w:E=>P.eval (-t w) ((chartAt Ω k).symm (a w))
 let signedZ:=fun w:E=>L (side*g*ε*((axisRead 1 w)-1/4),θ j.1 j.2 (u w))
 let q:=fun w:E=>((C.chart (.inr j)).symm (signedZ w)).val.2.val
 let x:=fun w:E=>c30rTod5LiftArmScreen center+ε • actualTwoRatioRindlerShape μ μ⁻¹ κ w
 1/4<axisRead 1 z→0<r z→(κ/2)*(r z)^2<η→l< -Real.log (r z)→a z∈(chartAt Ω k).target→
 u z∈(θ j.1 j.2).source→signedZ z∈(C.chart (.inr j)).target→
 ∀ᶠ w in 𝓝 z,(N.product (T+σ*(t w),q w)).val=H.flow.eval T (actualArmSpacetimeRead J₀ κ k (x w)):=by
 intro C ε μ r t a u signedZ q x band rp small deep az uy tz
 have tc:Continuous t:=t.continuous
 have rc:Continuous r:=(continuous_const (y:=ε)).mul (axisRead 1).continuous
 have ac:Continuous a:=continuous_const.add ((continuous_const (y:=ε)).smul ((axisRead 2).continuous.prodMk (axisRead 3).continuous))
 have uc:ContinuousAt u z:=pc.continuousAt.comp (tc.continuousAt.neg.prodMk (((chartAt Ω k).continuousAt_symm az).comp ac.continuousAt))
 have yc:ContinuousAt (fun w:E=>(θ j.1 j.2) (u w)) z:=((θ j.1 j.2).continuousAt uy).comp uc
 have nc:Continuous (fun w:E=>side*g*ε*((axisRead 1 w)-1/4)):=continuous_const.mul ((axisRead 1).continuous.sub continuous_const)
 have zc:ContinuousAt signedZ z:=L.continuous.continuousAt.comp (nc.continuousAt.prodMk yc)
 have sc:Continuous (fun w:E=>(κ/2)*(r w)^2):=continuous_const.mul (rc.pow 2)
 have lc:ContinuousAt (fun w:E=> -Real.log (r w)) z:=(Real.continuousAt_log rp.ne').comp rc.continuousAt |>.neg
 filter_upwards [(axisRead 1).continuous.continuousAt (lt_mem_nhds band),rc.continuousAt (lt_mem_nhds rp),
     sc.continuousAt (gt_mem_nhds small),lc (lt_mem_nhds deep),ac.continuousAt ((chartAt Ω k).open_target.mem_nhds az),
     uc ((θ j.1 j.2).open_source.mem_nhds uy),zc ((C.chart (.inr j)).open_target.mem_nhds tz)] with w win pr sm ld ang old tv
 change (1:ℝ)/4<axisRead 1 w at win
 have rr:c30rTod5NativeSignedAffineRadius false ε g (L.symm (signedZ w)).1=r w:=by
   rw [show L.symm (signedZ w)=(side*g*ε*((axisRead 1 w)-1/4),θ j.1 j.2 (u w)) from L.symm_apply_apply _]
   change ε/4+|side*g*ε*((axisRead 1 w)-1/4)|/g=ε*(axisRead 1 w)
   rw [abs_mul,abs_mul,abs_mul,signed,abs_of_pos gp,abs_of_pos (show 0<ε by change 0<4*Real.exp (-(c j.1));positivity),abs_of_pos (sub_pos.mpr win)]
   field_simp [gp.ne'] <;>ring
 have back:(θ j.1 j.2).symm (L.symm (signedZ w)).2=u w:=by
   rw [show L.symm (signedZ w)=(side*g*ε*((axisRead 1 w)-1/4),θ j.1 j.2 (u w)) from L.symm_apply_apply _]
   exact (θ j.1 j.2).left_inv old
 have eqQ:q w=(e j.1).symm (-Real.log (r w),u w):=by
   have h:=(c30rTod5_each_inner_terminal_chart_reads_its_inverse_at_the_actual_log_of_its_whole_signed_physical_radius e c p θ D L A dom read j g gp shape (signedZ w) tv).2.2.2.2.2.1
   change (e j.1).symm (-Real.log (c30rTod5NativeSignedAffineRadius false ε g (L.symm (signedZ w)).1),(θ j.1 j.2).symm (L.symm (signedZ w)).2)=q w at h
   rw [rr,back] at h;exact h.symm
 have twice:σ*(σ*t w)=t w:=by linear_combination (t w)*σg
 have y:P.eval (σ*(σ*t w)) (u w)=(chartAt Ω k).symm (a w):=by
   rw [twice];dsimp only [u];rw [←P.add,add_neg_cancel,P.zero]
 have ys:P.eval (σ*(σ*t w)) (u w)∈(chartAt Ω k).source:=by rw [y];exact (chartAt Ω k).map_target ang
 have read₀:=(c30rTod5_the_ordinary_positive_terminal_uses_its_actual_two_fixed_normal_ratios_at_every_original_clock_value N (e j.1) J₀ P κ kp σ l η flight event k (r w) pr sm ld (σ*t w) (u w) ys).2.2
 let b:=c30rTod5CanonicalTravelSlots.symm ((r w*μ)*Real.exp (κ*(σ*(σ*t w))),(r w*μ⁻¹)*Real.exp (-(κ*(σ*(σ*t w)))),(chartAt Ω k) (P.eval (σ*(σ*t w)) (u w)))
 have bval:b=x w:=by
   dsimp only [b];rw [y,(chartAt Ω k).right_inv ang,twice]
   apply c30rTod5CanonicalTravelSlots.injective
   rw [c30rTod5CanonicalTravelSlots.apply_symm_apply]
   apply Prod.ext
   · change _=(x w) 0;simp [x,r,t,actualTwoRatioRindlerShape,c30rTod5LiftArmScreen,eAxis,axisRead] <;>ring
   apply Prod.ext
   · change _=(x w) 1;simp [x,r,t,actualTwoRatioRindlerShape,c30rTod5LiftArmScreen,eAxis,axisRead] <;>ring
   change a w=((x w) 2,(x w) 3)
   apply Prod.ext <;>simp [x,a,actualTwoRatioRindlerShape,c30rTod5LiftArmScreen,eAxis,axisRead]
 change (N.product (σ*t w,(e j.1).symm (-Real.log (r w),u w))).val=actualArmSpacetimeRead J₀ κ k b at read₀
 rw [←eqQ,bval] at read₀
 rw [←read₀,N.flow (T+σ*t w) (q w),N.flow (σ*t w) (q w),H.flow.add]
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_same_ordinary_gaussian_positive_switch_reads_its_own_old_orbit_and_actual_spacetime_event_in_the_two_unequal_normal_units_on_a_full_neighborhood_for_any_common_time_translate
