import C30RSeatEndsOriginalOriginAtlas
import C30RSeatEndsTheTrueOrdinaryCutMapsIsometricallyWithInvertibleDerivativeIntoTheSameAngularRoomOfEitherPhysicalCornerFootR2
import TOD6_OTHER_END_ACTUAL_C30R_THE_METRIC_READ_FROM_THE_ACTUAL_ORDINARY_TIME_AND_ANGLE_SWEEP_IS_THE_POSITIVE_EUCLIDEAN_ANGLE_PAIRING_AT_ITS_CENTER
import TOD6_OTHER_END_ACTUAL_C30R_A_SMOOTH_MAP_INTO_THE_NATIVE_ORDINARY_SHEET_PULLS_BACK_THE_ORIGINAL_METRIC_BY_ITS_ACTUAL_ANGULAR_READER_ONLY_WITHOUT_ANY_EQUALITY_OF_CLOCKS
import TOD6_OTHER_END_ACTUAL_C30R_ANY_REGISTERED_DOUBLE_ROOM_OWNS_THE_GERM_AND_PHYSICAL_CLOSED_SIDE_OF_EVERY_NEARBY_SEPARATED_LABEL_SO_ITS_RETURN_ORIGIN_AT_A_DOUBLE_EVENT_IS_THE_LABEL_ITSELF
open Set Function Filter Metric Topology
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification Tod4 ClassificationInput
noncomputable section
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][MeasurableSpace M][BorelSpace M]
set_option maxHeartbeats 0
/-- An ordinary mark on the SAME edge, even in a mixed component, owns a real
smooth centred section writer. Its exact pullback metric at zero is the
ordinary Euclidean angle pairing; no smoothness of the full corner cut is used. -/
theorem the_original_R20_cut_face_at_each_ordinary_mark_of_a_possibly_mixed_component_pays_its_actual_full_two_slot_screen_metric_and_real_label_parametrization
    [T2Space M][SecondCountableTopology M]{H:ClassificationInput (M:=M) (S:=S)}(R:OriginalC30RSignedDegreeSection H)
    (u:edgeOf R.sectionSet)(b:Bool)(ord:u.val.point∈(if b then H.Hplus else H.Hminus)):
    let Y:=ℝ×ℝ;let I:=𝓘(ℝ,Y);let Ed:=edgeOf R.sectionSet
    ∃(O:Set Y)(N:Set Ed)(i:O≃ₜN)(y₀:O)(j:Y→M),
      IsOpen O ∧ IsOpen N ∧ y₀.val=0 ∧ (i y₀).val=u ∧
      j 0=u.val.point ∧ ContMDiffAt I STModel ∞ j 0 ∧
      (∀ᶠ y:O in 𝓝 y₀,j y.val=(i y).val.val.point) ∧
      (∀ᶠ y in 𝓝 (0:Y),j y∈(if b then H.HplusClosed else H.HminusClosed)) ∧
      ∀v w:Y,H.g (j 0) (mfderiv I STModel j 0 v) (mfderiv I STModel j 0 w)=v.1*w.1+v.2*w.2:=by
  classical
  intro Y I Ed
  let J:=if b then H else H.horizonTimeReverse
  obtain ⟨A,O,N,oo,no,_,i,y₀,h,yz,iu,hz,hr,_,ir,graph⟩:=
    H.every_ordinary_label_of_the_actual_whole_distinguished_finite_edge_gets_a_native_smooth_centered_generator_screen_from_its_own_marked_spacelike_germ
     R.sectionSet R.closed R.connected R.nonempty R.mixed u b ord
  let Z:=fun v:Y=>(show OriginalGeneratorTubeParameters from (h v,(v,0)))
  let j:=A.toPhysical ∘ Z
  have z0:Z 0=0:=by change (h 0,((0:Y),(0:ℝ)))=0;rw [hz];rfl
  have smoother:ContDiffAt ℝ ∞ Z 0:=hr.prodMk (contDiffAt_id.prodMk contDiffAt_const)
  have j0:j 0=u.val.point:=by change A.toPhysical (Z 0)=_;rw [z0,A.to_zero]
  have js:ContMDiffAt I STModel ∞ j 0:=(z0.symm ▸ A.smooth_to.self_of_nhds).comp 0 (contMDiffAt_iff_contDiffAt.mpr smoother)
  have near:=smoother.continuousAt.tendsto.eventually (z0.symm ▸ A.native_face)
  have side:∀ᶠ v in 𝓝 (0:Y),j v∈J.HplusClosed:=near.mono (fun v a=>a.2.1.mpr rfl)
  have read:(fun v:Y=>(A.read (j v)).2.1)=ᶠ[𝓝 0]id:=
    near.mono (fun _ a=>congrArg (fun z:OriginalGeneratorTubeParameters=>z.2.1) a.1)
  have dr:mfderiv I I (fun v:Y=>(A.read (j v)).2.1) 0=ContinuousLinearMap.id ℝ Y:=by
    rw [read.mfderiv_eq (I:=I) (I':=I),mfderiv_id];rfl
  have ob:u.val.point∈J.Hplus:=by
    cases v:b
    · have hu:u.val.point∈H.Hminus:=by simpa only [v,Bool.false_eq_true,ite_false] using ord
      have Q:J=H.horizonTimeReverse:=by simp only [J,v,Bool.false_eq_true,ite_false]
      rw [Q]
      exact ⟨H.horizonTimeReverse_future_horizon.symm ▸ hu.1,H.horizonTimeReverse_chronoFuture.symm ▸ hu.2⟩
    · simpa only [J,v,ite_true] using ord
  have g:J.g=H.g:=by cases b <;> rfl
  have closed:J.HplusClosed=(if b then H.HplusClosed else H.HminusClosed):=by
    cases b
    · exact H.horizonTimeReverse_future_horizon
    · rfl
  have fee:=A.the_original_physical_metric_of_any_smooth_map_tangent_to_the_true_ordinary_sheet_is_exactly_the_pullback_of_its_actual_angular_metric_through_the_same_native_reader (X:=Y) ob
  refine ⟨O,N,i,y₀,j,oo,no,yz,iu,j0,js,graph.mono (fun _ a=>a.symm),closed ▸ side,?_⟩
  intro v w
  have eq:=fee.self_of_nhds j 0 j0 (js.mdifferentiableAt (by simp)) side v w
  have ac:A.read (j 0)=0:=j0.symm ▸ A.read_center
  rw [g,ac,dr] at eq
  exact eq.trans (A.the_angular_metric_extracted_from_the_actual_ordinary_time_sweep_is_the_standard_positive_pairing_at_its_chosen_unnormalized_clock_origin v w)

/-- No arbitrary slide, assumed immersion or positive unspecified metric in
the corner/ordinary overlap. The registered label, the original chosen side,
the real angular chart of R20 and its complete physical metric comparisons
are all retained together. -/
theorem near_a_true_double_mark_each_ordinary_centre_has_an_actual_original_section_writer_whose_transition_into_any_registered_corner_foot_is_invertible_and_isometric
    [T2Space M][SecondCountableTopology M]{H:ClassificationInput (M:=M) (S:=S)}(R:OriginalC30RSignedDegreeSection H)
    (l:edgeOf R.sectionSet)(A:H.ActualDoubleAxisMark l.val)(double:l.val.point∈H.HplusClosed∩H.HminusClosed)
    (b:Bool)(F:A.room.ActualPhysicalFootChart b A.side):
    let Y:=ℝ×ℝ;let I:=𝓘(ℝ,Y);let V:=OriginalCornerTransversePlane A.room.axis;let Ed:=edgeOf R.sectionSet
    ∀ᶠ u:Ed in 𝓝 l,u.val.point∈(if b then H.Hplus else H.Hminus)→
      ∃(O:Set Y)(N:Set Ed)(i:O≃ₜN)(y₀:O)(j:Y→M),IsOpen O ∧ IsOpen N ∧ y₀.val=0 ∧ (i y₀).val=u ∧
      j 0=u.val.point ∧ ContMDiffAt I STModel ∞ j 0 ∧ (∀ᶠ y:O in 𝓝 y₀,j y.val=(i y).val.val.point) ∧
      let α:=fun v:Y=>(F.read (j v)).1
      ContDiffAt ℝ ∞ α 0 ∧
      (∀v w:Y,A.room.actualAngularLipMetric (α 0) (fderiv ℝ α 0 v) (fderiv ℝ α 0 w)=v.1*w.1+v.2*w.2) ∧
      Bijective (fderiv ℝ α 0) ∧ ∃T:OpenPartialHomeomorph Y V,0∈T.source ∧ α 0∈T.target ∧
        (∀v,T v=α v) ∧ T.symm (α 0)=0 ∧ ContDiffAt ℝ ∞ T.symm (α 0):=by
  classical
  intro Y I V Ed
  let q:=fun u:Ed=>u.val.point
  have qc:Continuous q:=OriginalExteriorSideGerm.point_continuous.comp continuous_subtype_val
  have raw:=A.the_physical_side_of_any_registered_double_room_gives_every_nearby_actual_separated_label_its_own_germ_and_identifies_any_same_event_origin_with_that_label double
  have lc:∀ᶠ u:Ed in 𝓝 l,q u∈closure A.side:=(continuous_subtype_val.tendsto l).eventually (raw.mono fun _ a=>a.1)
  have near:=the_genuine_positive_screen_of_an_ordinary_two_parameter_piece_of_the_cut_gives_an_invertible_smooth_angle_change_and_preserves_the_full_physical_metric_in_either_actual_corner_foot F
  filter_upwards [eventually_eventually_nhds.mpr lc,(qc.tendsto l).eventually near] with u side atF
  intro ordinary
  obtain ⟨O,N,i,y₀,j,oo,no,yz,iu,j0,js,jr,face,eu⟩:=
    the_original_R20_cut_face_at_each_ordinary_mark_of_a_possibly_mixed_component_pays_its_actual_full_two_slot_screen_metric_and_real_label_parametrization R u b ordinary
  have ct:Tendsto (fun v:O=>(i v).val) (𝓝 y₀) (𝓝 u):=iu ▸ (continuous_subtype_val.comp i.continuous).tendsto y₀
  have cr:∀ᶠ v:O in 𝓝 y₀,j v.val∈closure A.side:=by
    filter_upwards [jr,ct.eventually side] with v eq ok;rw [eq];exact ok
  have oc:𝓝[O] y₀.val=𝓝 y₀.val:=nhdsWithin_eq_nhds.mpr (oo.mem_nhds y₀.property)
  have all:∀ᶠ v:Y in 𝓝 0,j v∈closure A.side:=by
    rw [←yz,←oc,←map_nhds_subtype_val]
    exact cr
  have pos(v:Y)(non:v≠0):0<H.g (j 0) (mfderiv I STModel j 0 v) (mfderiv I STModel j 0 v):=by
    rw [eu];by_contra! le
    have a:v.1=0:=by by_contra x;nlinarith [sq_pos_of_ne_zero x,sq_nonneg v.2]
    have d:v.2=0:=by by_contra x;nlinarith [sq_pos_of_ne_zero x,sq_nonneg v.1]
    exact non (Prod.ext a d)
  obtain ⟨a,price,inv,left⟩:=atF j 0 j0 js (all.and face) pos
  exact ⟨O,N,i,y₀,j,oo,no,yz,iu,j0,js,jr,a,fun v w=>(price v w).symm.trans (eu v w),inv,left⟩
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.near_a_true_double_mark_each_ordinary_centre_has_an_actual_original_section_writer_whose_transition_into_any_registered_corner_foot_is_invertible_and_isometric
