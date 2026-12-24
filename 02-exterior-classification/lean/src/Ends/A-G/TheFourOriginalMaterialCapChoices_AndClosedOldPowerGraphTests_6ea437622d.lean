import C30RSeatEndsTheOriginalMixedTransitionReadsItsTrueInverseAngleOnceInsideBothOpenTailsAndPaysBothPhysicalCurvaturesOnTheInitialInstalledBandAtItsGivenUnchangedDepth
import C30RSeatEndsEveryAngularLabelOfTheAlreadyInstalledCountedFillingAtlasAndItsOwnExactCofinalLogDepthsSuppliesTheRealCycleFillingNeededByThePhysicalPressureComparison
import C30RSeatEndsEveryClosedPhysicalSwitchAndUnchangedRetainedPartOfTheSameChosenCountedCapHasItsTwoRealOldSolverCurvaturesAndBothPressuresOnEveryGenuineSheetR8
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
local instance c30rOldRegisteredOrbitPowerLane2225RealBook {G : ClassificationInput (M:=M) (S:=S)} : ChartedSpace SpaceModel (C30RBase G) := G.actualOrbitChartedSpace

set_option maxHeartbeats 0 in
theorem the_four_true_material_choices_of_one_already_installed_end_pay_the_old_graph_pressures_and_curvatures_from_its_actual_post_matching_clock_and_cofinal_book_alone (adm N₀:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
 (qa:N₀.electric=Qe.a)(qb:N₀.magnetic=Qe.b)(qψ:N₀.twist=Qe.ψ)
 (R:OriginalC30RSignedDegreeSection H)(F:ℝ→edgeOf R.sectionSet→edgeOf R.sectionSet)
 [Fintype (edgeComponents R.sectionSet)](c:edgeComponents R.sectionSet)[CompactSpace ↥c.val]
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
 ∀b>0,∀p∈Ioo (0:ℝ) 1,
 EveryTrueOldClosedTransitionPointOfTheChosenPhysicalCapPaysTheSameFiveSolverTests N₀ Qe atlas c κ b p (decide (κ=0)) X ∧
 EachActualOldRetainedPointInAnOriginalRegisteredEndHasBothSignedSolverPressuresAndCurvatures N₀ Qe atlas.log (some c) b p (decide (κ=0)):=by
 classical
 let ch:ChartedSpace Ω ↥c.val:=atlas.ch (some c)
 letI:=ch
 letI:ChartedSpace Ω (C30RTod5SharpRimAngle (fun i:edgeComponents R.sectionSet=>↥i.val) (some c)):=ch
 letI:ChartedSpace SpaceModel (C30RBase H):=H.actualOrbitChartedSpace
 intro X phase source b bp p hp
 rcases source with plain|mixed
 · letI:T2Space (ActualS1OriginalLabel H):=H.original_exterior_actual_separated_completion_is_Hausdorff
   have parts:=H.the_intrinsic_finite_edge_of_the_genuine_marked_section_has_a_finite_family_of_pairwise_disjoint_compact_open_connected_components_read_in_the_original_label_space R.sectionSet R.mixed
   have conn:IsConnected c.val:=by
     obtain ⟨x,hx⟩:=c.property
     exact hx ▸ ((parts.2.1 x).2.2).1
   let base:↥c.val:=Classical.choice (nonempty_subtype.mpr conn.nonempty)
   have cycles:=every_inner_angular_label_of_the_actual_sharp_filling_atlas_and_its_own_original_logarithmic_exhaustion_fills_every_one_of_its_genuine_mod_two_cycles_without_another_chart_choice H clockBook atlas room depth c base
   exact the_four_original_actual_cap_choices_each_pay_the_same_global_solvers_two_physical_pressures_and_opposite_curvatures_on_the_entire_closed_switch_and_all_deep_retained_orbit_points_with_their_true_labels adm N₀ Qe qa qb qψ R F c D e₀ U j0 (max l U.cut) κ (le_max_right _ _) atlas same sameCh
     (fun s hs y=>zero s (lt_of_le_of_lt (le_max_left _ _) hs) y) cycles X phase (Or.inl plain) b bp p hp
 · have raw:=the_same_chosen_physical_end_whichever_of_its_four_original_geometries_actually_occurred_has_both_old_solver_curvatures_and_positive_pressures_at_every_one_of_its_deep_retained_orbit_points adm N₀ Qe R F c D e₀ U j0 l κ atlas same sameCh.symm zero
   rw [sameCh] at raw
   refine ⟨?_,raw X phase (atlas.angle (some c)) (Or.inr mixed) b bp p hp⟩
   have both {Z:Type uM}[TopologicalSpace Z](m:↥c.val≃ₜZ)
       (pay:OriginalChosenMixedCapHasBothPhysicalPowerAndFirstJetOnItsSameOldAndInstalledAngularRooms.{_,_,uM,_} adm N₀ Qe R c U.chart ch l m D κ X phase (atlas.angle (some c))):
       EveryTrueOldClosedTransitionPointOfTheChosenPhysicalCapPaysTheSameFiveSolverTests N₀ Qe atlas c κ b p (decide (κ=0)) X:=by
       have kp:0<κ:=by obtain ⟨_,_,_,g,_⟩:=pay;exact g
       rw [show decide (κ=0)=false by simp [ne_of_gt kp]]
       exact the_actual_closed_double_normal_switch_of_the_same_counted_mixed_cap_pays_both_solver_curvatures_for_any_original_depth_of_the_event_reading adm N₀ Qe R c atlas U l same sameCh m D κ X phase pay b bp p hp
   rcases mixed with full|partialData
   · obtain ⟨O,t,incl,embed,pay⟩:=full
     exact both embed.isEmbedding.toHomeomorph pay
   · exact both (Homeomorph.refl _) partialData
end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.the_four_true_material_choices_of_one_already_installed_end_pay_the_old_graph_pressures_and_curvatures_from_its_actual_post_matching_clock_and_cofinal_book_alone
