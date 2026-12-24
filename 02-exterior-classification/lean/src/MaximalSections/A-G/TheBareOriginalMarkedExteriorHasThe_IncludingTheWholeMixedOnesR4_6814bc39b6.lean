import C30RTod5BeforeChoosingAnyAngularReturnTheActualOriginalEndRosterCountsExactlyItsOwnUnnormalizedPhysicalReadersR5
import C30RTod5TheWholeOriginalMeasuredR20ActionReturnsOnEachOfItsActualConnectedComponentsFromTheirOwnBoundaryCyclesR3

import C30RSeatSpin.OriginalPhysicalTheOriginalQuotientAndItsActualLogarithmicChartsPayTheirOwnBoundaryHomology


namespace EMClassification.C30RSeatEnds
open Set Filter Function Topology
open Tod4 ClassificationInput WedgeEdge Tod3.Recovery Tod3.RestHarmonic Tod3.SpinObstruction.C30RSeatSpin
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
  [T2Space M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]

/-- For a single original degree-one section and its true counted end roster, the genuine measured angle action on every component returns at a strictly positive time before any generator is renormalized. In particular complete and partly missing mixed ends retain that same original action, all physical prices, and a genuine common return without using an already smooth time offset. -/
theorem c30rTod5_the_bare_original_marked_exterior_pays_the_actual_F_return_for_every_original_angle_component_without_changing_R20_and_the_same_future_measured_missing_sectors_and_their_true_middle_angle_tags
 (H:ClassificationInput (M:=M) (S:=S))(core:H.OriginalMarkedCofinalCore)(z₀:H.FarLabel) :
 ∃R:OriginalC30RSignedDegreeSection H,(∀q:OrbitSpace H.flow H.outside,∃z:R.sectionSet,H.actualOrbitProjection z.val=q) ∧
 let E:=edgeOf R.sectionSet;let X:=H.originalPhysicalSeparatedDoubleSurface
 ∃(F:ℝ→E→E)(k:E→Bool×(M×SpaceTimeModel))(U:Set E)(b:U→X),
 IsOpen U ∧ doubleEdgeOf R⊆U ∧ (∀s y,F s y∈U↔y∈U) ∧ NativeMixedLabelDynamics R F k U b ∧
 (∀x:U,∀m:X,H.OriginalSignedCutRayOrigin (k x.val).1 (k x.val).2 m.val↔m=b x) ∧
 (∀u:U,∀s,∀z:U,z.val=F s u.val→b z=H.originalDoubleKillingLabel s (b u)) ∧
 ∃(B:(m:X)→H.ActualDoubleAxisMark m.val)(D:∀c:edgeComponents R.sectionSet,PhysicalReferenceForOneOriginalMark R c),
 (∀i,OriginalConcreteSourceOfItsMarkedComponent R F U b B i (D i)) ∧
 C30RTod5TheSameCountingRosterHasItsFutureMeasuredPartlyMissingSectorsWithTheirActualMiddleAngles R F k U b B D ∧
 (∀i,∃s>0,s≤(D i).use ∧ InjOn (D i).g {z|z.1.val<s}) ∧
 (∀i,∃v>0,v≤(D i).use ∧ ∀r:↥(Ioo (0:ℝ) (D i).a),r.val<v→
   actualPositiveMaterialPricesForTheNormalizedSection R (D i) r) ∧
 ∀ c:edgeComponents R.sectionSet,∃ p>0,∀y∈c.val,F p y=y := by
  classical
  obtain ⟨R,onto,F,k,U,b,uo,du,ui,dyn,read,act,B,D,owned,physical,measured,one,prices,r,rl,t,E,G,os,ot,outerRead,ins,apart,sep,d,dr,oc,late⟩:=
    c30rTod5_the_original_actual_degree_and_native_log_roster_use_their_own_unperiodized_ordinary_angles_and_mixed_references_retaining_all_native_input_prices_and_the_same_future_measured_missing_sectors_and_their_true_middle_angle_tags H core z₀
  let I := edgeComponents R.sectionSet
  let Y (i:I) := ↥i.val
  let lo (i:I) := -Real.log (t i)
  letI : Finite I :=
    (H.the_intrinsic_finite_edge_of_the_genuine_marked_section_has_a_finite_family_of_pairwise_disjoint_compact_open_connected_components_read_in_the_original_label_space R.sectionSet R.mixed).1.to_subtype
  obtain ⟨_,_,_,_,cut⟩:=
    the_same_actual_outer_and_inner_log_charts_pay_the_original_boundary_homology_before_either_maximal_graph
      (I:=I) (Y:=Y) H E G (Real.log r) d lo dr.le ot
      (fun i=>(ins i).2.2.1) (fun a ha=>oc a ha.le) (fun i=>(ins i).2.2.2.1)
      apart sep (late (d+1) (lt_add_one _).le (fun i=>lo i+1) (fun _=>lt_add_one _))
  unfold ActualCountedFiniteCutHomology at cut
  refine ⟨R,onto,F,k,U,b,uo,du,ui,dyn,read,act,B,D,owned,measured,one,prices,?_⟩
  intro c
  obtain ⟨x,hx⟩:=c.property
  let center : ↥c.val := ⟨x,hx ▸ mem_connectedComponent⟩
  have fill : ∀ z:NativeChain (↥c.val) 1,nativeDel1 (↥c.val) z=0→∃v:NativeChain (↥c.val) 2,nativeDel2 (↥c.val) v=z :=
    cut.2.2.1 c center
  exact c30rTod5_the_actual_measured_R20_action_on_each_original_component_has_a_real_common_positive_return
    R dyn uo du read c fill

end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.c30rTod5_the_bare_original_marked_exterior_pays_the_actual_F_return_for_every_original_angle_component_without_changing_R20_and_the_same_future_measured_missing_sectors_and_their_true_middle_angle_tags