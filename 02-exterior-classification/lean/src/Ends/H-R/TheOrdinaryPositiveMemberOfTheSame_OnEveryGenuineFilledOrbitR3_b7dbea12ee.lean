import C30RSeatEndsTheGenuinePositiveOrdinaryGaussianPaysTheTwoCurvaturesOfTheActualOldSolverAtEveryRetainedPointOfItsOwnFilledEndDirectlyFromTheChosenMaterialDataR2
import C30RSeatEndsOneFixedPhysicalOrdinaryGaussianAndItsOwnPositiveFermiWindowGiveTheTrueFiniteUnmodifiedAndInstalledPowerAndJetCoverOnTheIdenticalCompactAngularScreen
import C30RSeatEndsTheActualPositiveOrdinaryTravelCapKeepsItsOwnUnalteredAndInstalledPowerGraphFirstJetOnTheSameMeasuredAngularScreenR2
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

/- No independent finite cover, receiving chart, metric germ, or
pointwise barrier test is needed for an ordinary positive end that
belongs to the fixed cap choice of the old stationary horizon. -/
local instance c30rRetainedPhysicalOrbit2200 : ChartedSpace SpaceModel (C30RBase H) := H.actualOrbitChartedSpace
set_option maxHeartbeats 0 in
theorem the_ordinary_positive_member_of_the_fixed_cap_and_original_clock_roster_pays_the_caps_actual_unmodified_old_solver_tests_directly_at_every_retained_point
 (N₀:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
 (R:OriginalC30RSignedDegreeSection H){F:ℝ→edgeOf R.sectionSet→edgeOf R.sectionSet}
 (c:edgeComponents R.sectionSet)[CompactSpace ↥c.val][Fintype (Option (edgeComponents R.sectionSet))]
 (D:PhysicalReferenceForOneOriginalMark R c)(up:Bool)(T κ:ℝ)(kp:0<κ)
 (ch:ChartedSpace Ω ↥c.val)(u:↥c.val→ℝ)(V:ℝ×↥c.val→M)(N:(z:ℝ×↥c.val)→TVec (V z))
 (model:ActualNativeCofinalNormalizedChargedGaussianModel R F c up T ch D.P u V N κ) :
 letI:=ch
 let J:=fun(r:ℝ)(w:ℝ×↥c.val)=>(if up then H else H.horizonTimeReverse).actualExpBase (V w,r • N w)
 ∀(X:C30RTod5FixedNativePhysicalTerminalCapAngles ↥c.val),
 OriginalChosenOrdinaryPositiveCapOwnsItsTrueUnchangedAndInstalledPowerAndJet.{_,_,uM} N₀ Qe R c D up T κ ch u V N model X→
 ∀(book:C30RTod5ActualSharpFillingRimAtlas («Q»:=C30RBase H) (fun i:edgeComponents R.sectionSet=>↥i.val))
 (l:ℝ)(original:OpenPartialHomeomorph (C30RBase H) (ℝ×↥c.val))(time:M→ℝ)(j0:ℝ→↥c.val→M),
 OriginalPhysicalPositiveGravityRindlerFieldsOfThisSpecificOrdinaryTerminalClockAndItsZeroCut R c original up κ T ch J time j0→
 (∀s>l,∀y,(N₀.product (0,(book.log (some c)).symm (s,y))).val=j0 s y)→
 ∀b>0,∀p∈Ioo (0:ℝ) 1,EachActualOldRetainedPointInAnOriginalRegisteredEndHasBothSignedSolverPressuresAndCurvatures N₀ Qe book.log (some c) b p false:=by
 classical
 letI:=ch
 letI:IsManifold PC ∞ ↥c.val:=model.2.1
 intro J X paid book l original time j0 shape zero b bp p pp
 letI:ChartedSpace SpaceModel (C30RBase H):=H.actualOrbitChartedSpace
 let Src:=fun i:edgeComponents R.sectionSet=>↥i.val
 letI:ChartedSpace Ω (C30RTod5SharpRimAngle Src (some c)):=ch
 letI:IsManifold PC ∞ (C30RTod5SharpRimAngle Src (some c)):=model.2.1
 letI:CompactSpace (C30RTod5SharpRimAngle Src (some c)):=inferInstanceAs (CompactSpace ↥c.val)
 let σ:=orientedStationaryTime up 1
 have σg:σ^2=1:=by cases up <;> norm_num [σ,orientedStationaryTime]
 have ps:ContMDiff (RModel.prod PC) PC ∞ (fun z:ℝ×↥c.val=>D.P.eval z.1 z.2):=by
   obtain ⟨_,_,_,_,_,_,_,_,w,_⟩:=model
   exact w
 have event:∀s>l,∀y,(N₀.product (0,(book.log (some c)).symm (s,y))).val=J ((κ/2)*Real.exp (-s)^2) (-((2*s-Real.log (κ/2))/(2*κ)),y):=
   fun s ss y=>(zero s ss y).trans (shape.2.2.2.2 s y)
 have motion:∃η>0,∀r∈Ioo (0:ℝ) η,∀w:ℝ×↥c.val,∀t:ℝ,H.flow.eval t (J r w)=J r (w.1+σ*t,D.P.eval (σ*t) w.2):=by
   obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,η,hη,fl⟩:=model
   refine ⟨η,hη,?_⟩
   intro r hr w t
   have tt:orientedStationaryTime up (σ*t)=t:=by cases up <;> simp [σ,orientedStationaryTime]
   have v:=((fl r ⟨(neg_lt_zero.mpr hη).trans hr.1,hr.2⟩ w).2.1 (σ*t)).symm
   rwa [tt] at v
 obtain ⟨ηflight,ef,flight⟩:=motion
 obtain ⟨tr,B,η,ηp,sm,ti,pay⟩:=paid
 let γ:=fun (y:↥c.val)(v w:Ω)=>X.γ y v w
 let scr:=fun k:↥c.val=>c30rTod5LiteralAngularGramWrittenIn X.γ (chartAt Ω k)
 let speed:=fun (k:↥c.val)(n:Ω)=>σ • deriv (fun t:ℝ=>(chartAt Ω k) (D.P.eval t ((chartAt Ω k).symm n))) 0
 obtain ⟨room,_,recv⟩:=the_actual_ordinary_positive_normal_flight_and_its_fixed_Fermi_columns_already_have_a_common_finite_material_cover_from_their_local_retained_installed_and_first_jet_prices (Y:=C30RTod5SharpRimAngle Src) N₀ Qe book.log book.angle (some c) J κ σ l η D.P T B γ tr scr speed b p kp ηp originalClosedPowerAxisWindow (book.angleCover (some c)) (by
   intro k
   obtain ⟨U,uo,uk,good⟩:=pay k
   refine ⟨U,uo,uk,?_⟩
   intro K kc kr
   have v:=good K kc kr book k l event b p bp pp.1 pp.2 originalClosedPowerAxisWindow the_genuine_closed_power_axis_is_a_fixed_compact_window_in_the_actual_physical_four_ratio_coordinates.1 (fun z hz=>⟨(the_genuine_closed_power_axis_is_a_fixed_compact_window_in_the_actual_physical_four_ratio_coordinates.2.1 z hz).2.1,(the_genuine_closed_power_axis_is_a_fixed_compact_window_in_the_actual_physical_four_ratio_coordinates.2.1 z hz).2.2⟩)
   exact v)
 exact the_actual_ordinary_positive_end_on_its_fixed_unmodified_receiving_roster_pays_every_retained_point_both_physical_solver_signs_without_spacetime_or_metric_germ_inputs (Y:=C30RTod5SharpRimAngle Src) N₀ Qe book.log book.angle (some c) J κ σ l η D.P T B γ tr scr speed b p kp σg ηflight ef ps.continuous flight event room recv
end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.the_ordinary_positive_member_of_the_fixed_cap_and_original_clock_roster_pays_the_caps_actual_unmodified_old_solver_tests_directly_at_every_retained_point
