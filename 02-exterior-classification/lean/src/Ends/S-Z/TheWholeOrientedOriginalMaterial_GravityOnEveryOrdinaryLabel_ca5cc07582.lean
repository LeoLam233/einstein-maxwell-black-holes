import C30RSeatEndsAnOrdinaryComponentOfTheOriginalCountedSectionKeepsTheLiteralAffineChangeOfItsEntirePhysicalGeneratorClockAndTheActualStationaryAngularIsometryR2
import C30RSeatEndsThePointwiseReturningAngularTimeOnOneActualOrdinaryComponentHasAConstantAffineMultiplierAcrossAllItsGenuinePhysicalGeneratorsInEveryTruePositiveGaugeR2
open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod4 WedgeEdge
noncomputable section
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]

/-- On the entire ordinary component, the genuine affine sheet is acted on by the
original angular action from the counted exterior, for the actual stationary time
with the sign of this horizon. A period of that very action therefore fixes the
sheet's angular marks. The scalar is that of the original normal return. -/
theorem the_ordinary_material_time_sheet_of_the_original_degree_section_keeps_the_same_counted_angular_recipients_in_every_time_and_its_true_physical_period_has_one_affine_growth_rate
 {H:ClassificationInput (M:=M) (S:=S)}(R:OriginalC30RSignedDegreeSection H)
 {F:ℝ→edgeOf R.sectionSet→edgeOf R.sectionSet}{k U b}(dyn:NativeMixedLabelDynamics R F k U b)
 (c:edgeComponents R.sectionSet)(up:Bool)(ord:∀x∈c.val,x.val.point∈(if up then H.Hplus else H.Hminus))
 (p:ℝ)(hp:0<p)(fix:∀x∈c.val,F p x=x):
 let C:=c.val;let Q:=if up then H else H.horizonTimeReverse;let q:=fun x:C=>x.val.val.point
 ∃(v:edgeOf R.sectionSet→Bool×(M×SpaceTimeModel))(W:(z:M)→TVec z),
  H.IntrinsicMixedFiniteSectionMark (edgeOf R.sectionSet) v ∧
  (∀x:edgeOf R.sectionSet,FutureTimelike Q.g Q.timeDirection x.val.point (W x.val.point)) ∧
  let L:=fun x:C=>(q x,horizonObserverNormalize (Q.g (q x)) (v x.val).2.2 (W (q x)))
  ∃(chart:ChartedSpace (ℝ×ℝ) C)(P:ℝ→C→C)(B:ℝ→C→ℝ×ℝ)(h:ℝ→ℝ)(K:ℝ×C→ℝ)(κ:ℝ),
   letI:ChartedSpace (ℝ×ℝ) C:=chart
   ActualOriginalOrientedGNCClockData H Q up q L P B h K ∧
   (∀s t y,K (t+s,P s y)=readLift (B s y) (K (t,y))) ∧
   (∀s (y:C),(P s y).val=F (orientedStationaryTime up s) y.val) ∧
   (∀y:C,P p y=y) ∧ (∀y:C,(B p y).2⁻¹=Real.exp (κ*p)):=by
 classical
 intro C Q q
 obtain ⟨v,W,mv,wt,ch,P,B,h,K,data,act,pos⟩:=
   each_ordinary_component_of_the_same_signed_section_carries_the_actual_affine_return_on_its_own_generator_parameter_together_with_the_full_genuine_spacetime_and_angular_clock R c up ord
 letI : ChartedSpace (ℝ×ℝ) ↥C:=ch
 let L:=fun x:C=>(q x,horizonObserverNormalize (Q.g (q x)) (v x.val).2.2 (W (q x)))
 have rd(s:ℝ)(y:C):ActualAffineRead H (L (P s y)) (H.stationaryPhase (orientedStationaryTime up s) (L y)) (B s y):=data.2.2.2.2.1 s y
 let edge:=the_actual_finite_horizon_edge_lies_on_the_two_original_closed_horizons R
 have mr(y:C):(k y.val).1=up ∧ q y∈Q.Hplus ∧ Q.trueOrientedOrdinaryHorizonVelocity (q y) (k y.val).2.2:=
   (dyn.mark.an_ordinary_point_has_a_whole_relative_neighborhood_with_one_physical_sign_and_the_correct_intrinsic_future_generator_for_that_orientation edge y.val up (ord _ y.property)).self_of_nhds
 have scale(y:C):∃d:ℝ,0<d ∧ L y=phaseScale d (k y.val).2:=by
   have vr:Q.trueOrientedOrdinaryHorizonVelocity (q y) (v y.val).2.2:=
    ((mv.an_ordinary_point_has_a_whole_relative_neighborhood_with_one_physical_sign_and_the_correct_intrinsic_future_generator_for_that_orientation edge y.val up (ord _ y.property)).self_of_nhds).2.2
   obtain ⟨d,dp,eq⟩:=(Q.normalizing_either_native_clock_direction_of_a_genuine_ordinary_ray_by_any_future_observer_gives_a_positive_multiple_of_every_intrinsic_future_mark_and_the_same_original_affine_relation
      (q y) (mr y).2.1 (k y.val).2.2 (v y.val).2.2 (W (q y)) (mr y).2.2 (Or.inl vr) (wt y.val)).1
   exact ⟨d,dp,Prod.ext (dyn.mark y.val).1.symm eq⟩
 have norm:=H.real_positive_initial_phase_scalings_and_the_true_stationary_differential_preserve_membership_in_the_same_original_oriented_maximal_affine_generator
 have rel:=H.original_same_oriented_affine_generator_is_an_equivalence_on_actual_physical_phases
 have link(y:C):H.originalSameOrientedAffineGenerator (L y) (k y.val).2:=by
   obtain ⟨d,dp,eq⟩:=scale y
   exact norm.1 _ _ d dp eq
 have marks(s:ℝ)(y:C):(P s y).val=F (orientedStationaryTime up s) y.val:=by
   let t:=orientedStationaryTime up s
   let target:=P s y
   have f: H.originalSameOrientedAffineGenerator (L target) (H.stationaryPhase t (L y)):=by
    have a:=rd s y
    exact ⟨(B s y).1,a.1,(B s y).2,a.2.1,a.2.2⟩
   have a:H.originalSameOrientedAffineGenerator (H.stationaryPhase t (k y.val).2) (k target.val).2:=
    rel.trans (rel.symm (norm.2 _ _ t (link y))) (rel.trans (rel.symm f) (link target))
   apply (dyn.realizes t y.val target.val).mp
   apply (H.the_true_finite_generator_label_relation_has_an_exact_normal_form_even_when_no_bifurcation_origin_exists_and_is_preserved_by_the_original_entire_stationary_group.2.1
     ((k y.val).1,H.stationaryPhase t (k y.val).2) (k target.val) ((mr y).1.trans (mr target).1.symm)).mpr
   exact a
 have period(y:C):P p y=y:=by
   apply Subtype.ext
   rw [marks]
   cases up
   · change F (-p) y.val=y.val
     calc F (-p) y.val=F (-p) (F p y.val):=congrArg (F (-p)) (fix _ y.property).symm
          _=F ((-p)+p) y.val:=(dyn.add _ _ _).symm
          _=y.val:=by rw [neg_add_cancel,dyn.zero]
   · exact fix _ y.property
 obtain ⟨κ,price⟩:=the_true_return_of_an_actual_connected_ordinary_marked_component_has_one_real_logarithmic_rate_in_every_positive_observer_reading_of_the_same_physical_period R dyn c up ord p hp fix
 refine ⟨v,W,mv,wt,ch,P,B,h,K,κ,data,act,marks,period,?_⟩
 intro y
 obtain ⟨d,dp,eq⟩:=scale y
 have back:=rd p y
 rw [period,eq] at back
 exact price y d dp (B p y) back

end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_ordinary_material_time_sheet_of_the_original_degree_section_keeps_the_same_counted_angular_recipients_in_every_time_and_its_true_physical_period_has_one_affine_growth_rate
