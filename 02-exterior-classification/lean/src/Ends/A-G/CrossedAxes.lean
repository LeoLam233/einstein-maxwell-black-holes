import C30RSeatEndsPositiveOrigin
import TOD6_OTHER_END_ACTUAL_TWO_GENUINE_SPACETIME_CURVES_ISSUING_AT_ONE_POINT_WITH_STRICT_FUTURE_TIMELIKE_DIFFERENCE_OF_THEIR_PHYSICAL_VELOCITIES_HAVE_TIMELIKE_ORDERED_ENDPOINTS_FOR_ALL_SUFFICIENTLY_SHORT_POSITIVE_TIMES_R3
import TOD6_OTHER_END_ACTUAL_THE_ENTIRE_ACTUAL_CLOSURE_OF_AN_ACAUSAL_SEPARATED_SMOOTH_SECTION_HAS_NO_CHRONOLOGICALLY_COMPARABLE_PROJECTED_EDGE_POINTS_EVEN_WHEN_TWO_ORIGINAL_LABELS_HAVE_THE_SAME_EVENT
open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S] [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
  [T2Space M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]

private theorem skew_difference_is_timelike (B:ChartBilinear)(k n V:SpaceTimeModel)
    (kk:B k k=0)(nn:B n n=0)(back:B n k=B k n)(cross:0<B k n)(kf:B k V<0)(nf:0<B n V):
    B (k-n) (k-n)<0 ∧ B (k-n) V<0:=by
  constructor
  · simp only [map_sub,sub_apply,kk,nn,back];linarith
  · rw [map_sub,sub_apply];linarith

/-- At any actually registered bifurcation origin, every attained positive
point of the past axis is strictly chronologically BEFORE every attained
positive point of the future axis, with no restriction of either parameter
to the original local chart: only the short connecting piece is local. -/
theorem opposite_positive_axes_of_one_true_registered_origin_are_strictly_chronologically_separated_at_all_attained_times
    {H:ClassificationInput (M:=M) (S:=S)} {o:OriginalExteriorSideGerm (originalExteriorSideLabels H.outside)}
    (A:H.ActualDoubleAxisMark o) (r s:ℝ) (rp:0<r)(sp:0<s)(ri:r∈H.originalCenteredAffineDomain (A.phase true))
    (si:s∈H.originalCenteredAffineDomain (A.phase false)) :
    Chronological H.g H.timeDirection (H.originalCenteredAffinePhase (A.phase false) s).1 (H.originalCenteredAffinePhase (A.phase true) r).1 := by
  let p:=o.point
  let k:TVec p:=(A.phase true).2
  let n:TVec p:=(A.phase false).2
  let q:=fun (b:Bool)(t:ℝ)=>(H.originalCenteredAffinePhase (A.phase b) t).1
  let I:=fun b:Bool=>H.originalCenteredAffineDomain (A.phase b)
  have real(b:Bool):=H.the_original_maximal_centered_affine_geodesic_is_one_real_physical_phase_on_its_open_signed_parameter_interval_and_restricts_to_every_finite_true_geodesic_patch_with_that_initial_event_and_velocity (A.phase b)
  have ok(b:Bool):0∈I b:=(true_zero_read H (A.phase b)).1
  have st(b:Bool):q b 0=p:=show (H.originalCenteredAffinePhase (A.phase b) 0).1=(A.phase b).1 from congrArg Prod.fst (real b).2.2.1
  have geo(b:Bool):H.GeoAt (H.originalCenteredAffinePhase (A.phase b)) 0:=(real b).2.2.2.2 0 (ok b)
  have reg(b:Bool):MDifferentiableAt RModel STModel (q b) 0:=(geo b).physical_jet.1
  have wt(b:Bool):velocity (q b) 0=(A.phase b).2:=(geo b).physical_jet.2.trans (congrArg Prod.snd (real b).2.2.1)
  obtain ⟨nu,nl,fu,fl,positive⟩:=A.room.the_two_selected_native_outgoing_corner_axes_are_physically_future_and_past_null_for_the_actual_original_time_direction_and_have_strictly_positive_cross_pairing A.orientation
  let B:ChartBilinear:=H.g p
  let V:SpaceTimeModel:=H.timeDirection p
  have kol:=A.column true
  have nol:=A.column false
  have cross:0<B k n:=by
    change 0<H.g p (A.foot true).trueOutgoingClockColumn (A.foot false).trueOutgoingClockColumn
    rw [kol,nol];simpa [p] using positive
  have back:B n k=B k n:=actualMetric_symmetry H.g H.lorentz p n k
  have ek:=actual_double_axis_true_signed_initial_orientation A true
  have en:=actual_double_axis_true_signed_initial_orientation A false
  have kk:B k k=0:=ek.1
  have nn:B n n=0:=en.1
  have kf:B k V<0:=ek.2
  have nf:0<B n V:=en.2
  have future:FutureTimelike H.g H.timeDirection p (k-n):=skew_difference_is_timelike B k n V kk nn back cross kf nf
  have strict:=H.two_genuine_original_spacetime_curves_with_future_timelike_difference_of_initial_physical_velocities_have_a_real_timelike_piece_between_their_forward_endpoints_for_every_sufficiently_short_time p (q false) (q true) n k (st false) (st true) (reg false) (reg true) (heq_of_eq (wt false)) (heq_of_eq (wt true)) future
  have near(b:Bool):∀ᶠ e:ℝ in 𝓝[>] 0,e∈I b:=nhdsWithin_le_nhds ((real b).1.mem_nhds (ok b))
  have little:∀ᶠ e:ℝ in 𝓝[>] 0,e<r∧e<s:=Filter.Eventually.and (nhdsWithin_le_nhds (Iio_mem_nhds rp)) (nhdsWithin_le_nhds (Iio_mem_nhds sp))
  obtain ⟨t,join,tu,tl,tr,ts⟩:=(strict.and ((near true).and ((near false).and little))).exists
  have after:CausalReach H.g H.timeDirection (q true t) (q true r):=H.both_physical_time_orientations_of_the_actual_signed_affine_null_ray_own_their_original_ambient_causal_order_between_two_attained_events (A.phase true) true ek.1 ek.2 t tu r ri tr
  have before:CausalReach H.g H.timeDirection (q false s) (q false t):=H.both_physical_time_orientations_of_the_actual_signed_affine_null_ray_own_their_original_ambient_causal_order_between_two_attained_events (A.phase false) false en.1 en.2 t tl s si ts
  have mid:Chronological H.g H.timeDirection (q false t) (q true t):=Relation.TransGen.single join
  have joined:Chronological H.g H.timeDirection (q false s) (q true t):=(actual_ambient_causal_absorbs_strict H.g H.g_smooth H.lorentz H.timeDirection H.direction_continuous H.timelike_direction before).2 _ mid
  exact (actual_ambient_causal_absorbs_strict H.g H.g_smooth H.lorentz H.timeDirection H.direction_continuous H.timelike_direction after).1 _ joined

/-- In particular these two open outgoing axes can never both meet the
ambient closure of the very same original cut. No annulus is prescribed. -/
theorem opposite_positive_axes_of_a_true_bifurcate_origin_cannot_both_meet_the_same_R20_cut
    {H:ClassificationInput (M:=M) (S:=S)} (R:OriginalC30RSignedDegreeSection H)
    {o:OriginalExteriorSideGerm (originalExteriorSideLabels H.outside)}
    (A:H.ActualDoubleAxisMark o) (r s:ℝ)(rp:0<r)(sp:0<s)
    (ri:r∈H.originalCenteredAffineDomain (A.phase true))(si:s∈H.originalCenteredAffineDomain (A.phase false)) :
    ¬((H.originalCenteredAffinePhase (A.phase true) r).1∈closure ((Subtype.val:H.outside→M) '' R.sectionSet) ∧
      (H.originalCenteredAffinePhase (A.phase false) s).1∈closure ((Subtype.val:H.outside→M) '' R.sectionSet)) := by
  rintro ⟨onU,onL⟩
  exact (H.the_ambient_closure_and_every_separated_closure_of_the_same_original_DOC_acausal_cut_have_no_chronologically_related_endpoints_in_either_direction_including_coincident_events R.sectionSet R.acausal).1 _ onL _ onU
    (opposite_positive_axes_of_one_true_registered_origin_are_strictly_chronologically_separated_at_all_attained_times A r s rp sp ri si)
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.opposite_positive_axes_of_a_true_bifurcate_origin_cannot_both_meet_the_same_R20_cut
