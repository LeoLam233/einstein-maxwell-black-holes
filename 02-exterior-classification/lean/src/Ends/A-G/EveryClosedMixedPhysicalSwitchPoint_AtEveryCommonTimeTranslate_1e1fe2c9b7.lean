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

theorem the_full_actual_common_time_mixed_flight_identity_holds_on_the_genuine_open_spacetime_neighborhood_of_each_physical_closed_switch_event_on_either_page
 (N:RestActualOriginalPhysicalEndReceipt H τ)(e:∀i,OpenPartialHomeomorph Q (ℝ×Y i))(c:I→ℝ)
 (p:I→OpenPartialHomeomorph ℝ ℝ)(θ:∀i,J i→OpenPartialHomeomorph (Y i) Ω){φ:I→ℝ→ℝ}
 (D:C30RTod5SamePhysicalCutRadius e c φ)(L:(ℝ×Ω)≃L[ℝ]SpaceModel)
 (A:ActualFillingOriginalInteriorAndTerminalCharts (D.radius∘(Subtype.val:c30rTod5SameOriginalCut e c→Q)) Q (Σ i,J i) Ω)
 (dom:∀j,(A.terminal j).source=Subtype.val ⁻¹' (c30rTod5PhysicalRimChart e p θ j).source)
 (read:∀j q,q∈(A.terminal j).source→((A.terminal j q).1.val,(A.terminal j q).2)=c30rTod5PhysicalRimChart e p θ j q.val)
 (j:Σ i,J i)(g:ℝ)(gp:0<g)(shape:∀s,(p j.1) s=g*(Real.exp (-s)-Real.exp (-(c j.1))))
 {Z:Type*}[TopologicalSpace Z](mark:Y j.1≃ₜZ)(G:Ω×Z→M)(κ η l:ℝ)(P:StationaryFlow (Y j.1))
 (flight:∀r∈Ioo (0:ℝ) η,∀t y,(r*Real.exp (κ*t),r*Real.exp (-(κ*t)))∈truePositiveNormalSquare η→
    H.flow.eval t (G ((r,r),mark y))=G ((r*Real.exp (κ*t),r*Real.exp (-(κ*t))),mark (P.eval t y)))
 (event:∀s>l,∀y,(N.product (0,(e j.1).symm (s,y))).val=G ((Real.exp (-s),Real.exp (-s)),mark y))
 (k:Z)(B:OriginalCountedPhysicalRindlerPatch H G κ k)(center:Ω)(side T:ℝ)(signed:|side|=1)(pc:Continuous (fun u:ℝ×Y j.1=>P.eval u.1 u.2))(z:E):
 let C:=A.closedWrittenDoubleCover.repackNative L
 let ε:=c30rTod5OriginalRatioScale false (c j.1)
 let r:=fun w:E=>ε*(axisRead 1 w)
 let t:=axisRead (0:Ix4)
 let a:=fun w:E=>center+ε • (axisRead 2 w,axisRead 3 w)
 let u:=fun w:E=>P.eval (-t w) (mark.symm (B.θ.symm (a w)))
 let signedZ:=fun w:E=>L (side*g*ε*((axisRead 1 w)-1/4),θ j.1 j.2 (u w))
 let q:=fun w:E=>((C.chart (.inr j)).symm (signedZ w)).val.2.val
 let x:=fun w:E=>c30rTod5LiftArmScreen center+ε • actualTwoRatioRindlerShape 1 1 κ w
 let ab:=fun w:E=>(r w*Real.exp (κ*t w),r w*Real.exp (-(κ*t w)))
 (1/4 < axisRead 1 z) → (r z∈Ioo (0:ℝ) η) → (l < -Real.log (r z)) → (a z∈B.θ.target) →
 (u z∈(θ j.1 j.2).source) → (signedZ z∈(C.chart (.inr j)).target) →
 (ab z∈truePositiveNormalSquare η) → x z∈B.O →
 ∀ᶠ w in 𝓝 z,(N.product (T+t w,q w)).val=H.flow.eval T (B.X (x w)):=by
 intro C ε r t a u signedZ q x ab rz rr ll az uy zz ww xx
 have tc:Continuous t:=t.continuous
 have rc:Continuous r:=(continuous_const (y:=ε)).mul (axisRead 1).continuous
 have ac:Continuous a:=continuous_const.add ((continuous_const (y:=ε)).smul ((axisRead 2).continuous.prodMk (axisRead 3).continuous))
 have uc:ContinuousAt u z:=pc.continuousAt.comp (tc.continuousAt.neg.prodMk (mark.symm.continuous.continuousAt.comp ((B.θ.continuousAt_symm az).comp ac.continuousAt)))
 have yc:ContinuousAt (fun w:E=>(θ j.1 j.2) (u w)) z:=((θ j.1 j.2).continuousAt uy).comp uc
 have nc:Continuous (fun w:E=>side*g*ε*((axisRead 1 w)-1/4)):=
    continuous_const.mul ((axisRead 1).continuous.sub continuous_const)
 have zc:ContinuousAt signedZ z:=L.continuous.continuousAt.comp (nc.continuousAt.prodMk yc)
 have ps:= (both_material_normal_ratios_and_the_genuine_receiving_angle_are_smooth_in_the_same_rescaled_rindler_room 1 1 κ).1
 have xc:Continuous x:=continuous_const.add ((continuous_const (y:=ε)).smul ps.continuous)
 have logc:ContinuousAt (fun w:E=> -Real.log (r w)) z:=(Real.continuousAt_log rr.1.ne').comp rc.continuousAt |>.neg
 have abc:Continuous ab:=(rc.mul (Real.continuous_exp.comp (continuous_const.mul tc))).prodMk (rc.mul (Real.continuous_exp.comp ((continuous_const.mul tc).neg)))
 have ow:IsOpen (truePositiveNormalSquare η):=isOpen_Ioo.prod isOpen_Ioo
 filter_upwards [(axisRead 1).continuous.continuousAt (lt_mem_nhds rz),rc.continuousAt (isOpen_Ioo.mem_nhds rr),
   logc (lt_mem_nhds ll),ac.continuousAt (B.θ.open_target.mem_nhds az),
   uc ((θ j.1 j.2).open_source.mem_nhds uy),zc ((C.chart (.inr j)).open_target.mem_nhds zz),
   abc.continuousAt (ow.mem_nhds ww),xc.continuousAt (B.O.isOpen.mem_nhds xx)] with w hw hr hl ha hu hZ hab hx
 exact the_unrounded_positive_mixed_angular_blowup_on_the_original_double_is_its_literal_true_four_dimensional_receiving_event_in_every_translated_time_window N e c p θ D L A dom read j g gp shape mark G κ η l P flight event k B center side T signed w hw.le hr hl ha hu hZ hab hx
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_full_actual_common_time_mixed_flight_identity_holds_on_the_genuine_open_spacetime_neighborhood_of_each_physical_closed_switch_event_on_either_page
