import C30RSeatEndsTheGenuineExtremeChargedCorotatingGaussianPaysTheTwoCurvaturesOfTheActualOldSolverAtEveryRetainedPointOfItsOwnFilledEndDirectlyFromTheChosenMaterialDataR3
import C30RSeatEndsTheSingleChosenExtremeTravelCapOwnsItsTrueUnchangedAndInstalledRayPressuresCurvaturesAndFirstJetInTheSameOriginalChargedGaussianDensityAndFlowR2
import C30RSeatEndsTwoStrictOldSolverCurvaturesOnEachOriginalRetainedMaterialPointOfItsOwnRegisteredRadialEndAreOneIntrinsicFivePartReceipt
namespace EMClassification.Tod4
open Set Filter Function Topology Metric TopologicalSpace ContinuousLinearMap C30RSeatEnds WedgeEdge ClassificationInput
open Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance
open scoped Manifold Topology ContDiff
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "Ω"=>(ℝ×ℝ)
local notation "PC"=>𝓘(ℝ,Ω)
local notation "E"=>SpaceTimeModel
universe uM uS
variable {M:Type uM}{S:Type uS}[TopologicalSpace M][ChartedSpace E M]
  [TopologicalSpace S][ChartedSpace SpaceModel S][IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
  [T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]
  {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}

open Tod3.StationaryTransform


/- The charged coefficients, orbital period, corotation, fixed cap,
and unmodified solver tests use the one physical ordinary extremal
model already chosen by the canonical four-end roster. -/
set_option maxHeartbeats 0 in
theorem the_same_charged_extreme_member_of_the_fixed_original_cap_and_clock_roster_directly_pays_the_real_old_solver_graph_tests_everywhere_on_its_unmodified_deep_retained_section
 (N₀:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
 (R:OriginalC30RSignedDegreeSection H){F:ℝ→edgeOf R.sectionSet→edgeOf R.sectionSet}
 (c:edgeComponents R.sectionSet)[CompactSpace ↥c.val][Fintype (edgeComponents R.sectionSet)]
 (D:PhysicalReferenceForOneOriginalMark R c)(up:Bool)(T:ℝ)
 (ch:ChartedSpace Ω ↥c.val)(u:↥c.val→ℝ)(V:ℝ×↥c.val→M)(N:(z:ℝ×↥c.val)→TVec (V z))
 (model:ActualNativeCofinalNormalizedChargedGaussianModel R F c up T ch D.P u V N 0) :
 letI:=ch
 letI:ChartedSpace SpaceModel (C30RBase H):=H.actualOrbitChartedSpace
 let J:=fun(r:ℝ)(w:ℝ×↥c.val)=>(if up then H else H.horizonTimeReverse).actualExpBase (V w,r • N w)
 ∀(X:C30RTod5FixedNativePhysicalTerminalCapAngles ↥c.val)(j0:ℝ→↥c.val→M),
 OriginalChosenExtremeCapHasBothPhysicalPowerAndFirstJetOnItsSameOldAndInstalledAngularRooms N₀ Qe R c D up ch J j0 X→
 ∀(book:C30RTod5ActualSharpFillingRimAtlas («Q»:=C30RBase H) (fun i:edgeComponents R.sectionSet=>↥i.val))
 (l:ℝ),
 (let ee:OpenPartialHomeomorph (C30RBase H) (ℝ×↥c.val):=book.log (some c)
  ContMDiffOn (RModel.prod PC) CutModel ∞ ee.symm ee.target)→
 (∀s>l,∀y,(N₀.product (0,(book.log (some c)).symm (s,y))).val=j0 s y)→
 ∀b>0,∀p∈Ioo (0:ℝ) 1,EachActualOldRetainedPointInAnOriginalRegisteredEndHasBothSignedSolverPressuresAndCurvatures N₀ Qe book.log (some c) b p true:=by
 classical
 letI:=ch
 letI:ChartedSpace SpaceModel (C30RBase H):=H.actualOrbitChartedSpace
 intro J X j0 paid book l es zero b bp p pp
 obtain ⟨hm,A,Γ,W,Φ,complete,xΓ,xγ,xY,xW,tr,TL,prices⟩:=paid
 letI:=hm
 let Src:=fun i:edgeComponents R.sectionSet=>↥i.val
 letI:ChartedSpace Ω (C30RTod5SharpRimAngle Src (some c)):=ch
 letI:IsManifold PC ∞ (C30RTod5SharpRimAngle Src (some c)):=hm
 letI:CompactSpace (C30RTod5SharpRimAngle Src (some c)):=inferInstanceAs (CompactSpace ↥c.val)
 obtain ⟨owns,gs,pos,pde,fixed,invP,rad,drift,smooth,init,icv,add,inv,gram,per,actual,comm,wr⟩:=complete
 obtain ⟨act,ret⟩:=prices p pp b bp
 let σ:=orientedStationaryTime up 1
 have σg:σ^2=1:=by cases up <;> norm_num [σ,orientedStationaryTime]
 have ps:ContMDiff (RModel.prod PC) PC ∞ (fun z:ℝ×↥c.val=>D.P.eval z.1 z.2):=by
   obtain ⟨_,_,_,_,_,_,_,_,w,_⟩:=model
   exact w
 have event:∀s>l,∀y,(N₀.product (0,(book.log (some c)).symm (s,y))).val=J (Γ y*Real.exp (-s)) (-Real.exp s,Φ (y,s)):=
   fun s ss y=>(zero s ss y).trans (wr s y)
 have motion:∃η>0,∀r∈Ioo (0:ℝ) η,∀w:ℝ×↥c.val,∀t:ℝ,H.flow.eval t (J r w)=J r (w.1+σ*t,D.P.eval (σ*t) w.2):=by
   obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,η,hη,fl⟩:=model
   refine ⟨η,hη,?_⟩
   intro r hr w t
   have tt:orientedStationaryTime up (σ*t)=t:=by cases up <;> simp [σ,orientedStationaryTime]
   have v:=((fl r ⟨(neg_lt_zero.mpr hη).trans hr.1,hr.2⟩ w).2.1 (σ*t)).symm
   rwa [tt] at v
 obtain ⟨ηflight,ef,flight⟩:=motion

 exact the_actual_extreme_charged_end_on_its_fixed_unmodified_receiving_roster_pays_every_retained_point_both_physical_solver_signs_without_spacetime_or_metric_germ_inputs τ Qe R c J Γ Φ D.P up A tr p b l ηflight ef gs.continuous pos N₀ book.log book.angle σ σg invP inv comm flight event ps.continuous ps es act ret
end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.the_same_charged_extreme_member_of_the_fixed_original_cap_and_clock_roster_directly_pays_the_real_old_solver_graph_tests_everywhere_on_its_unmodified_deep_retained_section
