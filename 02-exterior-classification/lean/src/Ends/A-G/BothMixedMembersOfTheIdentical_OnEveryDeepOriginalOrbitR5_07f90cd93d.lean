import C30RSeatEndsTwoStrictOldSolverCurvaturesOnEachOriginalRetainedMaterialPointOfItsOwnRegisteredRadialEndAreOneIntrinsicFivePartReceipt
import C30RSeatEndsTheSameFixedMixedCapWithItsOwnTwoNormalPowerAndFirstJetDataSuppliesOneJointFiniteReceivingAtlasForAllTheRetainedAndInstalledRadialPowerSigns
import C30RSeatEndsTheTwoGenuineMixedPositiveSectorsPaysTheTwoCurvaturesOfTheActualOldSolverAtEveryRetainedPointOfItsOwnFilledEndDirectlyFromTheChosenMaterialDataR3
namespace EMClassification.Tod4
open Set Filter Function Topology ClassificationInput Tod4 WedgeEdge Tod3.RestHarmonic Tod3.ChartCovariance Tod3.StationaryTransform Tod3.StationaryRicci
open C30RSeatEnds TopologicalSpace Metric
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false
local notation "E" => SpaceTimeModel
local notation "PC" => 𝓘(ℝ,ℝ×ℝ)
local notation "Ω" => (ℝ×ℝ)
universe uM uS
variable {M:Type uM}{S:Type uS}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]

variable [T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]
set_option backward.isDefEq.respectTransparency false

/- Both genuine mixed geometries read the actual retained barrier on
the fixed cap. The disconnected Fermi coordinate choices never enter
the solver statement and do not entail a second chosen cap. -/
local instance c30rRetainedPhysicalOrbit2201 {H:ClassificationInput (M:=M) (S:=S)} : ChartedSpace SpaceModel (C30RBase H) := H.actualOrbitChartedSpace
set_option maxHeartbeats 0 in
theorem both_genuine_mixed_members_of_the_fixed_cap_choice_pay_the_unmodified_double_solver_test_for_every_real_retained_angle_and_the_identical_material_radius
 {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}(adm N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
 (R:OriginalC30RSignedDegreeSection H)(c:edgeComponents R.sectionSet)[CompactSpace ↥c.val][Fintype (Option (edgeComponents R.sectionSet))]
 (actualEnd:OpenPartialHomeomorph (C30RBase H) (ℝ×↥c.val))(ch:ChartedSpace Ω ↥c.val)
 (l:ℝ){Z:Type*}[TopologicalSpace Z](mark:↥c.val≃ₜZ)(D:PhysicalReferenceForOneOriginalMark R c)(κ:ℝ):
 letI:=ch
 ∀(X:C30RTod5FixedNativePhysicalTerminalCapAngles ↥c.val)(phase:C30RTod5ActualCommonCapAngularPhase X)(θ:↥c.val→OpenPartialHomeomorph ↥c.val Ω),
 OriginalChosenMixedCapHasBothPhysicalPowerAndFirstJetOnItsSameOldAndInstalledAngularRooms.{_,_,uM,_} adm N Qe R c actualEnd ch l mark D κ X phase θ→
 ∀(atlas:C30RTod5ActualSharpFillingRimAtlas («Q»:=C30RBase H) (fun i:edgeComponents R.sectionSet=>↥i.val)),
 atlas.log (some c)=actualEnd→atlas.ch (some c)=ch→∀b>0,∀p∈Ioo (0:ℝ) 1,
 EachActualOldRetainedPointInAnOriginalRegisteredEndHasBothSignedSolverPressuresAndCurvatures N Qe atlas.log (some c) b p false:=by
 classical
 letI:=ch
 intro X phase θ src atlas same chosen b bp p hp
 obtain ⟨η,G,A,kp,ep,finite,event,move,ap,an,dr,ga,ar,sc,hm,receivers⟩:=
   c30r_the_fixed_mixed_terminal_cap_and_its_own_two_normal_physical_writer_pay_a_single_finite_system_of_real_receiving_bodies_for_the_installed_and_retained_curvatures_and_the_entire_installed_first_jet adm N Qe R c actualEnd ch l mark D κ X phase θ src
 letI:=hm
 letI:ChartedSpace SpaceModel (C30RBase H):=H.actualOrbitChartedSpace
 let C:=fun i:edgeComponents R.sectionSet=>↥i.val
 letI:ChartedSpace Ω (C30RTod5SharpRimAngle C (some c)):=ch
 letI:IsManifold PC ∞ (C30RTod5SharpRimAngle C (some c)):=hm
 let B:=fun k:Z=>originalRindlerRoomOnItsVerySameMeasuredOpenFoot (A k)
 let Fp:=fun z:ℝ×Z=>mark (D.P.eval z.1 (mark.symm z.2))
 obtain ⟨tr,sm,inv,lim,pay⟩:=receivers
 obtain ⟨room,_,cover⟩:=pay atlas same chosen b p bp hp.1 hp.2 originalClosedPowerAxisWindow the_genuine_closed_power_axis_is_a_fixed_compact_window_in_the_actual_physical_four_ratio_coordinates.1 (fun z hz=>(the_genuine_closed_power_axis_is_a_fixed_compact_window_in_the_actual_physical_four_ratio_coordinates.2.1 z hz).2)
 have pc:Continuous (fun z:ℝ×↥c.val=>D.P.eval z.1 z.2):=by rw [←ap];exact phase.smooth.continuous
 have flight:∀r∈Ioo (0:ℝ) η,∀t y,(r*Real.exp (κ*t),r*Real.exp (-(κ*t)))∈truePositiveNormalSquare η→
     H.flow.eval t (G ((r,r),mark y))=G ((r*Real.exp (κ*t),r*Real.exp (-(κ*t))),mark (D.P.eval t y)):=by
   intro r hr t y hit
   have rr:clockedOriginalNormalMove κ t (r,r)=(r*Real.exp (κ*t),r*Real.exp (-(κ*t))):=by
     change (Real.exp (κ*t)*r,Real.exp (-(κ*t))*r)=_
     exact Prod.ext (mul_comm _ _) (mul_comm _ _)
   simpa only [rr] using move t (r,r) ⟨hr,hr⟩ (rr.symm ▸ hit) y
 have ev:∀s>l,∀y,(N.product (0,(atlas.log (some c)).symm (s,y))).val=G ((Real.exp (-s),Real.exp (-s)),mark y) :=by
   intro s hs y
   rw [same]
   exact event s hs y
 exact the_actual_entire_mixed_positive_end_on_its_fixed_unmodified_receiving_roster_pays_every_retained_point_both_physical_solver_signs_without_spacetime_or_metric_germ_inputs (Y:=C30RTod5SharpRimAngle C) N Qe atlas.log atlas.angle (some c) mark G κ η l D.P Fp B (tr∘mark.symm) b p (fun y v w=>X.γ y v w) pc flight ev room cover
end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.both_genuine_mixed_members_of_the_fixed_cap_choice_pay_the_unmodified_double_solver_test_for_every_real_retained_angle_and_the_identical_material_radius
