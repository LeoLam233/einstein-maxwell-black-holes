import C30RSeatEndsTheFourOriginalMaterialCapChoicesReadTheirOwnTerminalClocksAndTheirActualCofinalFillingBookDirectlyForTheFullUnchangedAndClosedOldPowerGraphTests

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
local instance c30rTod5OldPhysicalPowerFromTheActualFiniteRoster {G : ClassificationInput (M:=M) (S:=S)} : ChartedSpace SpaceModel (C30RBase G) := G.actualOrbitChartedSpace


set_option pp.universes true in
#check @the_four_true_material_choices_of_one_already_installed_end_pay_the_old_graph_pressures_and_curvatures_from_its_actual_post_matching_clock_and_cofinal_book_alone

private def c30rTod5ParentOptionFintype (I : Type uM) [Fintype I] : Fintype (Option I) := inferInstance

set_option maxHeartbeats 0 in
/-- The already installed fixed old packet in the actual counted
book pays both tested power pieces at the original parameter.
The old roster only needs to be finite. The enumeration used
by the physical per-end theorem is taken inside this proof and
does not alter the enumeration of the solved double. -/
theorem c30rTod5_at_one_the_actual_fixed_physical_old_book_of_this_finite_roster_pays_its_two_true_power_test_receipts (adm N₀:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
 (qa:N₀.electric=Qe.a)(qb:N₀.magnetic=Qe.b)(qψ:N₀.twist=Qe.ψ)
 (R:OriginalC30RSignedDegreeSection H)(F:ℝ→edgeOf R.sectionSet→edgeOf R.sectionSet)
 [Finite (edgeComponents R.sectionSet)] [chosen : Fintype (Option (edgeComponents R.sectionSet))] (c:edgeComponents R.sectionSet)[CompactSpace ↥c.val]
 (D:PhysicalReferenceForOneOriginalMark R c)
 (e₀:OpenPartialHomeomorph (C30RBase H) (ℝ×↥c.val))
 {old:ActualGraphNativeLogClockCollars (C30RBase H) (Option (edgeComponents R.sectionSet))}
 (U:C30RTod5OneActualNormalizedInnerRimClock adm (Y:=↥c.val) old (some c))
 (j0:ℝ→↥c.val→M)(l κ:ℝ)
 (atlas:C30RTod5ActualSharpFillingRimAtlas («Q»:=C30RBase H) (fun i:edgeComponents R.sectionSet=>↥i.val))
 (same:atlas.log (some c)=U.chart)(sameCh:U.charted=atlas.ch (some c))
 (zero:∀s>l,∀y,(N₀.product (0,U.chart.symm (s,y))).val=j0 s y)
 (clockBook:ActualGraphNativeLogClockCollars (C30RBase H) (Option (edgeComponents R.sectionSet)))
 (room:∀j,(clockBook.room j:Set _)=(atlas.log j).source)
 (depth:∀j,clockBook.depth j=fun q=>(atlas.log j q).1):
 letI:ChartedSpace Ω ↥c.val:=atlas.ch (some c)
 ∀(X:C30RTod5FixedNativePhysicalTerminalCapAngles ↥c.val)(phase:C30RTod5ActualCommonCapAngularPhase X),
 OriginalSameChoiceEndCapFeedsItsActualRetainedAndInstalledPowerAndFirstJets.{_,_,uM} adm N₀ Qe R F c D e₀ U.chart j0 U.time.t l (atlas.ch (some c)) κ X phase (atlas.angle (some c))→
 EveryTrueOldClosedTransitionPointOfTheChosenPhysicalCapPaysTheSameFiveSolverTests N₀ Qe atlas c κ
   (1:ℝ) (1/2:ℝ) (decide (κ=0)) X ∧
 EachActualOldRetainedPointInAnOriginalRegisteredEndHasBothSignedSolverPressuresAndCurvatures N₀ Qe atlas.log (some c)
   (1:ℝ) (1/2:ℝ) (decide (κ=0)):=by
 classical
 let I := edgeComponents R.sectionSet
 let canonicalI : Fintype I := Fintype.ofFinite I
 let canonical : Fintype (Option I) := @c30rTod5ParentOptionFintype I canonicalI
 intro X phase source
 let Paid (j:Fintype (Option I)) : Prop :=
   letI : Fintype (Option I) := j
   EveryTrueOldClosedTransitionPointOfTheChosenPhysicalCapPaysTheSameFiveSolverTests N₀ Qe atlas c κ
     (1:ℝ) (1/2:ℝ) (decide (κ=0)) X ∧
   EachActualOldRetainedPointInAnOriginalRegisteredEndHasBothSignedSolverPressuresAndCurvatures N₀ Qe atlas.log (some c)
     (1:ℝ) (1/2:ℝ) (decide (κ=0))
 have hp : (1/2:ℝ) ∈ Ioo (0:ℝ) 1 := by constructor <;> norm_num
 have measured : Paid canonical := by
   letI : Fintype I := canonicalI
   letI : Fintype (Option I) := canonical
   exact the_four_true_material_choices_of_one_already_installed_end_pay_the_old_graph_pressures_and_curvatures_from_its_actual_post_matching_clock_and_cofinal_book_alone
     (M:=M) (S:=S) (H:=H) (τ:=τ) adm N₀ Qe qa qb qψ R F c D e₀ (old:=old) U j0 l κ atlas same sameCh zero clockBook room depth X phase source
     1 zero_lt_one (1/2) hp
 have enumeration : canonical = chosen := Subsingleton.elim _ _
 exact (congrArg Paid enumeration).mp measured

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_at_one_the_actual_fixed_physical_old_book_of_this_finite_roster_pays_its_two_true_power_test_receipts
