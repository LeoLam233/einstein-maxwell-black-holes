import C30RSeatEndsEveryFixedGenuineEndOfTheSameOriginalMatchedClockOwnsTheSingleCapPhaseAndAngleChooserForItsFullRetainedAndInstalledPowerAndFirstJetAndPureCapTestsR4
import C30RSeatEndsTheChosenOriginalExtremeChargedCapOfTheFixedTerminalBookPaysTheRealOldSolverSignsAtEveryPointOfItsEntireClosedTransitionIncludingBothEdgesR5
import C30RSeatEndsTheSameSpecificPositiveOrdinaryCapOfTheRegisteredClockPaysBothRealOldSolverPressureAndCurvatureSignsAtAllClosedTransitionPointsOfItsOwnActualInstalledFillingR4
import C30RSeatEndsEachOfTheTwoAuthenticMixedChoicesOfTheSameRegisteredCapPaysBothOldSolverPowerGraphSignsAtTheEntireClosedTransitionOfEveryActualSelectedFilledEndR6
import C30RSeatEndsAllFourPhysicalSourcesOfTheOneOriginalCapChoiceGiveBothActualOldSolverCurvatureSignsAtEverySufficientlyDeepRetainedPointOfTheSameSpecifiedFillingR4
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



open Tod3.SpinObstruction.C30RSeatSpin
/- The same registered charged end, physical normalized orbit product, cap,
phase, angle, and true cutoff. The thresholds precede the concrete
truncation. This is the non-cap part of the old even-height comparison:
on both sheets the whole closed transition and the strictly old remainder
give the same two strictly positive pressures and opposite curvatures. -/
local instance c30rOldRegisteredOrbitPowerLane2225 {G : ClassificationInput (M:=M) (S:=S)} : ChartedSpace SpaceModel (C30RBase G) := G.actualOrbitChartedSpace

set_option maxHeartbeats 0 in
theorem the_four_original_actual_cap_choices_each_pay_the_same_global_solvers_two_physical_pressures_and_opposite_curvatures_on_the_entire_closed_switch_and_all_deep_retained_orbit_points_with_their_true_labels (adm N₀:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
 (qa:N₀.electric=Qe.a)(qb:N₀.magnetic=Qe.b)(qψ:N₀.twist=Qe.ψ)
 (R:OriginalC30RSignedDegreeSection H)(F:ℝ→edgeOf R.sectionSet→edgeOf R.sectionSet)
 [Fintype (edgeComponents R.sectionSet)](c:edgeComponents R.sectionSet)[CompactSpace ↥c.val]
 (D:PhysicalReferenceForOneOriginalMark R c)
 (e₀:OpenPartialHomeomorph (C30RBase H) (ℝ×↥c.val))
 {old:ActualGraphNativeLogClockCollars (C30RBase H) (Option (edgeComponents R.sectionSet))}
 (U:C30RTod5OneActualNormalizedInnerRimClock adm (Y:=↥c.val) old (some c))
 (j0:ℝ→↥c.val→M)(l κ:ℝ)(late:U.cut≤l)
 (atlas:C30RTod5ActualSharpFillingRimAtlas («Q»:=C30RBase H) (fun i:edgeComponents R.sectionSet=>↥i.val))
 (same:atlas.log (some c)=U.chart)(sameCh:U.charted=atlas.ch (some c))
 (zero:∀s>l,∀y,(N₀.product (0,U.chart.symm (s,y))).val=j0 s y)
 (cycles:∀z:NativeChain ↥c.val 1,nativeDel1 ↥c.val z=0→∃w:NativeChain ↥c.val 2,nativeDel2 ↥c.val w=z):
 letI:ChartedSpace Ω ↥c.val:=atlas.ch (some c)
 ∀(X:C30RTod5FixedNativePhysicalTerminalCapAngles ↥c.val)(phase:C30RTod5ActualCommonCapAngularPhase X),
 OriginalSameChoiceEndCapFeedsItsActualRetainedAndInstalledPowerAndFirstJets.{_,_,uM} adm N₀ Qe R F c D e₀ U.chart j0 U.time.t l (atlas.ch (some c)) κ X phase (atlas.angle (some c))→
 ∀b>0,∀p∈Ioo (0:ℝ) 1,
 EveryTrueOldClosedTransitionPointOfTheChosenPhysicalCapPaysTheSameFiveSolverTests N₀ Qe atlas c κ b p (decide (κ=0)) X ∧
 EachActualOldRetainedPointInAnOriginalRegisteredEndHasBothSignedSolverPressuresAndCurvatures N₀ Qe atlas.log (some c) b p (decide (κ=0)):=by
 classical
 let ch:ChartedSpace Ω ↥c.val:=atlas.ch (some c)
 letI:=ch
 letI:ChartedSpace Ω (C30RTod5SharpRimAngle (fun i:edgeComponents R.sectionSet=>↥i.val) (some c)):=ch
 letI:ChartedSpace SpaceModel (C30RBase H):=H.actualOrbitChartedSpace
 intro X phase source b bp p hp
 have event:∀s>l,∀y,(N₀.product (0,(atlas.log (some c)).symm (s,y))).val=j0 s y:=by
   intro q hq y;rw [same];exact zero q hq y
 have raw:=the_same_chosen_physical_end_whichever_of_its_four_original_geometries_actually_occurred_has_both_old_solver_curvatures_and_positive_pressures_at_every_one_of_its_deep_retained_orbit_points adm N₀ Qe R F c D e₀ U j0 l κ atlas same sameCh.symm zero
 rw [sameCh] at raw
 refine ⟨?_,raw X phase (atlas.angle (some c)) source b bp p hp⟩
 rcases source with plain|mixed
 · obtain ⟨up,T,u,V,N,model,tp,period,_,_,branch⟩:=plain
   rcases branch with ⟨rfl,charge⟩|⟨kp,gammaOne,_,ap,an,_,shape,regular⟩
   · rw [show decide ((0:ℝ)=0)=true by simp]
     exact the_same_extreme_charged_clock_screen_and_cap_of_the_fixed_end_book_pay_both_real_solver_pressures_and_curvatures_on_the_whole_actual_closed_switch N₀ Qe qa qb qψ R c atlas D up T tp ⟨T,tp,period⟩ u V N model cycles X j0 charge l event b bp p hp
   · rw [show decide (κ=0)=false by simp [ne_of_gt kp]]
     have xY:∀y,X.Y y=orientedStationaryTime up 1 • mfderiv RModel PC (fun t=>D.P.eval t y) 0 (1:ℝ):=by
       intro y
       let leg (t:ℝ)(A:StationaryFlow ↥c.val):Ω:=t • mfderiv RModel PC (fun z=>A.eval z y) 0 (1:ℝ)
       have first:X.Y y=leg phase.ang phase.action:=phase.angRead y
       exact first.trans ((congrArg (fun r:ℝ=>leg r phase.action) an).trans (congrArg (leg (orientedStationaryTime up 1)) ap))
     exact the_one_fixed_ordinary_positive_physical_cap_and_its_original_Gaussian_pay_the_old_solvers_both_pressures_and_curvatures_on_the_whole_genuine_closed_transition N₀ Qe R c atlas D up T κ kp u V N model X gammaOne xY regular l e₀ U.time.t j0 shape event b bp p hp
 · have both {Z:Type uM}[TopologicalSpace Z](m:↥c.val≃ₜZ)
       (pay:OriginalChosenMixedCapHasBothPhysicalPowerAndFirstJetOnItsSameOldAndInstalledAngularRooms.{_,_,uM,_} adm N₀ Qe R c U.chart ch l m D κ X phase (atlas.angle (some c))):
       EveryTrueOldClosedTransitionPointOfTheChosenPhysicalCapPaysTheSameFiveSolverTests N₀ Qe atlas c κ b p (decide (κ=0)) X:=by
       have kp:0<κ:=by obtain ⟨_,_,_,g,_⟩:=pay;exact g
       rw [show decide (κ=0)=false by simp [ne_of_gt kp]]
       exact the_same_counted_mixed_double_normal_cap_with_its_chosen_material_screen_pays_both_actual_old_solver_curvatures_at_every_closed_switch_point_including_the_two_edges adm N₀ Qe R c atlas U l late same sameCh m D κ X phase pay b bp p hp
   rcases mixed with full|partialData
   · obtain ⟨O,t,incl,embed,pay⟩:=full
     exact both embed.isEmbedding.toHomeomorph pay
   · exact both (Homeomorph.refl _) partialData
end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.the_four_original_actual_cap_choices_each_pay_the_same_global_solvers_two_physical_pressures_and_opposite_curvatures_on_the_entire_closed_switch_and_all_deep_retained_orbit_points_with_their_true_labels
