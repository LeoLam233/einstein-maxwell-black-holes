import C30RSeatEndsObserverClock
import C30RSeatEndsTheSameCommonPeriodCoversEveryMissingOriginByAnInvariantOpenOrdinaryBandWhoseActualMaximalGeneratorsEachHaveTheirTrueAdvancingAffineModelR3

open Set Filter Function
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open ClassificationInput
noncomputable section
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]

/-- The original compact R20 section supplies a common observer on its physical
projection. A sign band V can fail to be closed. Only the actual periodic
orbit of the source point is used as compact in the old unique-read result.
Uniqueness glues these along all orbits at once. The sign-adjusted period
is measured by the same multiplier in ANY of the original intrinsic
normalizations, not merely in our smooth observer's frame. -/
theorem one_true_original_smooth_observer_yields_the_unique_actual_all_time_affine_gain_on_the_entire_invariant_ordinary_band_of_the_selected_mixed_component
    {H:ClassificationInput (M:=M) (S:=S)}(R:OriginalC30RSignedDegreeSection H)
    {F:ℝ→edgeOf R.sectionSet→edgeOf R.sectionSet}{k U b}(dyn:NativeMixedLabelDynamics R F k U b)
    (sg:Bool)(V:Set (edgeOf R.sectionSet))(inv:∀s x,x∈V→F s x∈V)
    (ord:∀x∈V,x.val.point∈(if sg then H.Hplus else H.Hminus))
    (T:ℝ)(tp:0<T)(period:∀x∈V,F T x=x):
    let Ed:=edgeOf R.sectionSet;let Q:=if sg then H else H.horizonTimeReverse
    let P:=fun (s:ℝ)(x:V)=>(⟨F s x.val,inv s _ x.property⟩:V)
    ∃(W:(p:M)→TVec p),(∀x:Ed,FutureTimelike Q.g Q.timeDirection x.val.point (W x.val.point)) ∧
     (∀m:M,∀z∈(extChartAt STModel m).target,ContDiffAt ℝ ∞ (writtenTime W m) z) ∧
     let L:=fun x:V=>(x.val.val.point,horizonObserverNormalize (Q.g x.val.val.point) (k x.val).2.2 (W x.val.val.point))
     ∃B:ℝ→V→ℝ×ℝ,(∀s y,let z:=H.stationaryPhase s (L (P (-s) y))
        ActualAffineRead H (L y) z (B s y) ∧ ∀e,ActualAffineRead H (L y) z e→e=B s y) ∧
      (∀s t y,B (s+t) (P s y)=(readLift (B s (P s y)) (B t y).1,(B s (P s y)).2*(B t y).2)) ∧
      (∀s y e,ActualAffineRead Q (Q.stationaryPhase s (L y)) (L (P (orientedStationaryTime sg s) y)) e →
        reverseRead e=B (orientedStationaryTime sg s) (P (orientedStationaryTime sg s) y)) ∧
      ∀y:V,∀e:ℝ×ℝ,ActualAffineRead H (k y.val).2 (H.stationaryPhase (orientedStationaryTime sg T) (k y.val).2) e→
        (B (orientedStationaryTime sg T) y).2=e.2:=by
  classical
  intro Ed Q P
  obtain ⟨W,hW,ws⟩:=Q.horizon_generator_smooth_actual_observer_on_compact (R.mixed.1.image OriginalExteriorSideGerm.point_continuous)
  have future(x:Ed):FutureTimelike Q.g Q.timeDirection x.val.point (W x.val.point):=hW _ ⟨x.val,x.property,rfl⟩
  refine ⟨W,future,ws,?_⟩
  intro L
  have zero(x:V):P 0 x=x:=Subtype.ext (dyn.zero x.val)
  have add(s t:ℝ)(x:V):P (s+t) x=P s (P t x):=Subtype.ext (dyn.add s t x.val)
  have iffRead(s:ℝ)(y:V):∃!a:ℝ×ℝ,ActualAffineRead H (L y) (H.stationaryPhase s (L (P (-s) y))) a:=by
    let f:=fun t:ℝ=>F t y.val
    let C:=Set.range f
    have per:Periodic f T:=by intro t;change F (t+T) y.val=F t y.val;rw [dyn.add,period _ y.property]
    have fc:Continuous f:=dyn.motion.comp (continuous_id.prodMk continuous_const)
    have compact:IsCompact C:=by change IsCompact (range f);rw [←per.image_Icc tp 0];exact isCompact_Icc.image fc
    have inside:C⊆V:=by rintro _ ⟨u,rfl⟩;exact inv u _ y.property
    have invariant(t:ℝ)(a:C):F t a.val∈C:=by obtain ⟨u,e⟩:=a.property;exact ⟨t+u,(dyn.add t u y.val).trans (congrArg (F t) e)⟩
    let o:C:=⟨y.val,⟨0,dyn.zero y.val⟩⟩
    obtain ⟨read,paid,_⟩:=
      the_normalized_physical_drifts_on_every_original_compact_invariant_ordinary_region_give_one_measured_cocycle
        R F dyn.motion dyn.zero dyn.add k dyn.mark (fun t x=>(dyn.realizes t x (F t x)).mpr rfl) C compact invariant sg
        (fun z hz=>ord z (inside hz)) W future
    exact ⟨read s o,(paid s o).1,(paid s o).2⟩
  let B:=fun s y=>(iffRead s y).choose
  have actual(s:ℝ)(y:V):ActualAffineRead H (L y) (H.stationaryPhase s (L (P (-s) y))) (B s y) ∧
      ∀e,ActualAffineRead H (L y) (H.stationaryPhase s (L (P (-s) y))) e→e=B s y:=(iffRead s y).choose_spec
  refine ⟨B,actual,genuine_stationary_read_cocycle H L P B zero add actual,?_,?_⟩
  · intro s y e he
    let t:=orientedStationaryTime sg s
    have back:P (-t) (P t y)=y:=by rw [←add,neg_add_cancel,zero]
    apply (actual t (P t y)).2
    rw [back];exact actual_read_reverses (revert_local_stationary_read_without_reversing_its_physical_affine_parameter H sg s _ _ e he)
  · intro y e he
    let z:=(k y.val).2;let t:=orientedStationaryTime sg T
    have plus:P T y=y:=Subtype.ext (period _ y.property)
    have minus:P (-T) y=y:=by calc
      _=P (-T) (P T y):=by rw [plus]
      _=y:=by rw [←add,neg_add_cancel,zero]
    have back:P (-t) y=y:=by cases sg <;> simp only [t,orientedStationaryTime,Bool.false_eq_true,ite_false,ite_true,neg_neg] <;> assumption
    have edge:=the_actual_finite_horizon_edge_lies_on_the_two_original_closed_horizons R
    have data:=(dyn.mark.an_ordinary_point_has_a_whole_relative_neighborhood_with_one_physical_sign_and_the_correct_intrinsic_future_generator_for_that_orientation edge y.val sg (ord _ y.property)).self_of_nhds
    obtain ⟨c,cp,sc⟩:=
      (Q.normalizing_either_native_clock_direction_of_a_genuine_ordinary_ray_by_any_future_observer_gives_a_positive_multiple_of_every_intrinsic_future_mark_and_the_same_original_affine_relation
        y.val.val.point data.2.1 z.2 z.2 (W y.val.val.point) data.2.2 (Or.inl data.2.2) (future y.val)).1
    have scale:L y=phaseScale c z:=Prod.ext (dyn.mark y.val).1.symm sc
    obtain ⟨_,lin,_⟩:=H.the_true_stationary_action_on_original_physical_phases_composes_with_the_original_time_sum_and_commutes_with_rescaling_the_physical_velocity
    have charge:=independently_positive_scaling_both_original_phases_transports_the_exact_physical_affine_reading H he cp cp
    have matchGain:originalAffineGaugeRead c c e=B t y:=by
      apply (actual t y).2;rw [back,scale,lin];exact charge
    change (B t y).2=e.2
    rw [←matchGain];change c*e.2/c=e.2;field_simp [cp.ne'] <;> ring
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.one_true_original_smooth_observer_yields_the_unique_actual_all_time_affine_gain_on_the_entire_invariant_ordinary_band_of_the_selected_mixed_component