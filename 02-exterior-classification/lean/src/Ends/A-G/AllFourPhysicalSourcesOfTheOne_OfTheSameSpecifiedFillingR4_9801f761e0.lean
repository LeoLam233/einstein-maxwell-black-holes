import C30RSeatEndsEveryFixedGenuineEndOfTheSameOriginalMatchedClockOwnsTheSingleCapPhaseAndAngleChooserForItsFullRetainedAndInstalledPowerAndFirstJetAndPureCapTestsR4
import C30RSeatEndsBothMixedMembersOfTheIdenticalSelectedPhysicalCapRosterPayBothActualOldRetainedSolverCurvaturesOnEveryDeepOriginalOrbitR5
import C30RSeatEndsTheOrdinaryPositiveMemberOfTheSameGlobalCapRosterAutomaticallyPaysItsOwnActualRetainedPhysicalGraphSignsOnEveryGenuineFilledOrbitR3
import C30RSeatEndsTheOriginalExtremeChargedMemberOfTheSameGlobalCapRosterAutomaticallyPaysItsOwnRetainedPhysicalGraphTestsAtEveryGenuinePointOfTheFilledOldEndR2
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


/- Retained-region part of the old comparison on the one installed cap.
The radius is chosen before the cut, point, sheet, and receiving chart.
The one fixed normalized orbit packet supplies its own reverse derivative. -/
local instance c30rOldRegisteredOrbitPowerLane2224 {G : ClassificationInput (M:=M) (S:=S)} : ChartedSpace SpaceModel (C30RBase G) := G.actualOrbitChartedSpace

set_option maxHeartbeats 0 in
theorem the_same_chosen_physical_end_whichever_of_its_four_original_geometries_actually_occurred_has_both_old_solver_curvatures_and_positive_pressures_at_every_one_of_its_deep_retained_orbit_points
 (adm N₀:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
 (R:OriginalC30RSignedDegreeSection H)(F:ℝ→edgeOf R.sectionSet→edgeOf R.sectionSet)
 [Fintype (edgeComponents R.sectionSet)](c:edgeComponents R.sectionSet)[CompactSpace ↥c.val]
 (D:PhysicalReferenceForOneOriginalMark R c)
 (e₀:OpenPartialHomeomorph (C30RBase H) (ℝ×↥c.val))
 {old:ActualGraphNativeLogClockCollars (C30RBase H) (Option (edgeComponents R.sectionSet))}
 (U:C30RTod5OneActualNormalizedInnerRimClock adm (Y:=↥c.val) old (some c))
 (j0:ℝ→↥c.val→M)(l κ:ℝ)
 (atlas:C30RTod5ActualSharpFillingRimAtlas («Q»:=C30RBase H) (fun i:edgeComponents R.sectionSet=>↥i.val))
 (same:atlas.log (some c)=U.chart)(sameCh:atlas.ch (some c)=U.charted)
 (zero:∀s>l,∀y,(N₀.product (0,U.chart.symm (s,y))).val=j0 s y):
 letI:=U.charted
 ∀(X:C30RTod5FixedNativePhysicalTerminalCapAngles ↥c.val)(phase:C30RTod5ActualCommonCapAngularPhase X)(θ:↥c.val→OpenPartialHomeomorph ↥c.val Ω),
 OriginalSameChoiceEndCapFeedsItsActualRetainedAndInstalledPowerAndFirstJets.{_,_,uM} adm N₀ Qe R F c D e₀ U.chart j0 U.time.t l U.charted κ X phase θ→
 ∀b>0,∀p∈Ioo (0:ℝ) 1,
 EachActualOldRetainedPointInAnOriginalRegisteredEndHasBothSignedSolverPressuresAndCurvatures N₀ Qe atlas.log (some c) b p (decide (κ=0)):=by
 classical
 letI:=U.charted
 letI : ChartedSpace Ω (C30RTod5SharpRimAngle (fun i:edgeComponents R.sectionSet=>↥i.val) (some c)):=U.charted
 letI:ChartedSpace SpaceModel (C30RBase H):=H.actualOrbitChartedSpace
 intro X phase θ source b bp p hp
 have bound:∀s>l,∀y,(N₀.product (0,(atlas.log (some c)).symm (s,y))).val=j0 s y:=by
   intro u hu y;rw [same];exact zero u hu y
 rcases source with plain|mixed
 · obtain ⟨up,T,u,V,N,model,_,_,_,_,branch⟩:=plain
   rcases branch with ⟨rfl,charge⟩|⟨kp,_,_,_,_,_,shape,regular⟩
   · have smooth:ContMDiffOn (RModel.prod PC) CutModel ∞ (atlas.log (some c)).symm (atlas.log (some c)).target:=by
       simpa only [same] using U.smooth.2
     rw [show decide ((0:ℝ)=0)=true by simp]
     exact
       the_same_charged_extreme_member_of_the_fixed_original_cap_and_clock_roster_directly_pays_the_real_old_solver_graph_tests_everywhere_on_its_unmodified_deep_retained_section N₀ Qe R c D up T U.charted u V N model X j0 charge atlas l smooth bound b bp p hp
   · rw [show decide (κ=0)=false by simp [ne_of_gt kp]]
     exact
       the_ordinary_positive_member_of_the_fixed_cap_and_original_clock_roster_pays_the_caps_actual_unmodified_old_solver_tests_directly_at_every_retained_point N₀ Qe R c D up T κ kp U.charted u V N model X regular atlas l e₀ U.time.t j0 shape bound b bp p hp
 · have fromMixed{Z:Type uM}[TopologicalSpace Z](m:↥c.val≃ₜZ)
       (pay:OriginalChosenMixedCapHasBothPhysicalPowerAndFirstJetOnItsSameOldAndInstalledAngularRooms.{_,_,uM,_} adm N₀ Qe R c U.chart U.charted l m D κ X phase θ):
       EachActualOldRetainedPointInAnOriginalRegisteredEndHasBothSignedSolverPressuresAndCurvatures N₀ Qe atlas.log (some c) b p (decide (κ=0)):=by
       have kp:0<κ:=by obtain ⟨_,_,_,k,_⟩:=pay;exact k
       rw [show decide (κ=0)=false by simp [ne_of_gt kp]]
       exact
         both_genuine_mixed_members_of_the_fixed_cap_choice_pay_the_unmodified_double_solver_test_for_every_real_retained_angle_and_the_identical_material_radius adm N₀ Qe R c U.chart U.charted l m D κ X phase θ pay atlas same sameCh b bp p hp
   rcases mixed with full|partialData
   · obtain ⟨O,t,incl,openEmb,pay⟩:=full
     exact fromMixed openEmb.isEmbedding.toHomeomorph pay
   · exact fromMixed (Homeomorph.refl _) partialData
end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.the_same_chosen_physical_end_whichever_of_its_four_original_geometries_actually_occurred_has_both_old_solver_curvatures_and_positive_pressures_at_every_one_of_its_deep_retained_orbit_points
