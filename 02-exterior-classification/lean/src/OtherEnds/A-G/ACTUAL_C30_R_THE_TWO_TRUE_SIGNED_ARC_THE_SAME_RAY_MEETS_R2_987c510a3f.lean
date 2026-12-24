import TOD6_OTHER_END_ACTUAL_C30R_TWO_ACTUAL_REGISTERED_DOUBLE_LABELS_ON_THE_SAME_REAL_ORIENTED_AFFINE_GENERATOR_OF_THE_SAME_SIGN_MUST_COINCIDE_IN_THE_SEPARATED_COMPLETION_R8

import TOD6_OTHER_END_ACTUAL_C30R_THE_ORIGINAL_FUTURE_NULL_INITIAL_VELOCITY_RETAINS_ITS_ENERGY_AND_STRICT_PHYSICAL_ORIENTATION_ON_THE_ENTIRE_ACTUALLY_ATTAINED_SIGNED_MAXIMAL_AFFINE_INTERVAL_R3

import TOD6_OTHER_END_ACTUAL_C30R_REVERSING_THE_TIME_ORIENTATION_AND_THE_KILLING_FIELD_OF_THE_ORIGINAL_SPACETIME_PRESERVES_THE_EXACT_MAXIMAL_AFFINE_PARAMETER_DOMAIN_AND_EVERY_PHYSICAL_EVENT_AND_VELOCITY_R2

import TOD6_OTHER_END_ACTUAL_C30R_ANY_NONZERO_TRUE_NULL_VELOCITY_OF_AN_ORDINARY_ORIGINAL_HORIZON_ARC_AT_AN_ARBITRARY_NATIVE_TIME_IS_AN_ORIENTED_OR_REVERSE_ORIENTED_PHYSICAL_MARK_OF_THAT_EXACT_EVENT_R4

open Set Filter Function Metric
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 6500
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

namespace ClassificationInput
private theorem sameRay_transports_actual_future_null_direction
    (H:ClassificationInput (M:=M) (S:=S)) (z w:M×SpaceTimeModel)
    (E:H.flightEnergy z=0) (F:H.flightDirection z<0) (R:H.originalSameOrientedAffineGenerator z w):
    H.flightEnergy w=0 ∧ H.flightDirection w<0:=by
  obtain ⟨t,ht,a,ap,eq⟩:=R
  obtain ⟨es,ts⟩:=H.the_original_future_null_initial_velocity_stays_null_and_physically_future_at_every_signed_parameter_of_its_maximal_affine_geodesic z E F t ht
  rw [eq] at es ts
  let v:TVec w.1:=w.2
  change H.g w.1 (a • v) (a • v)=0 at es
  change H.g w.1 (a • v) (H.timeDirection w.1)<0 at ts
  change H.g w.1 v v=0 ∧ H.g w.1 v (H.timeDirection w.1)<0
  have outer (b:TVec w.1):H.g w.1 (a • v) b=a*H.g w.1 v b:=
    congrArg (fun f:TVec w.1 →L[ℝ] ℝ=>f b) ((H.g w.1).map_smul a v)
  have inner:H.g w.1 v (a • v)=a*H.g w.1 v v:=(H.g w.1 v).map_smul a v
  rw [outer,inner] at es
  rw [outer] at ts
  refine ⟨?_,?_⟩
  · simpa only [mul_eq_zero,ap.ne',false_or] using es
  · by_contra no
    exact (not_lt_of_ge (mul_nonneg ap.le (le_of_not_gt no))) ts

theorem ActualDoubleAxisMark.either_actual_outgoing_axis_owns_its_fixed_physical_null_time_orientation_at_every_signed_flight_of_its_entire_true_maximal_ray
    [MeasurableSpace M][BorelSpace M]{H:ClassificationInput (M:=M) (S:=S)}
    {l:OriginalExteriorSideGerm (originalExteriorSideLabels H.outside)}
    (A:H.ActualDoubleAxisMark l)(b:Bool)(w:M×SpaceTimeModel)(R:H.originalSameOrientedAffineGenerator (A.phase b) w):
    let B:=if b then H else H.horizonTimeReverse
    B.flightEnergy w=0 ∧ B.flightDirection w<0:=by
  let D:=A.room;let p:=l.point;let G:=coordTensor H.g p;let z:=extChartAt STModel p p
  let K:= -chartGradient G (originalCornerAmbientConormal D.frame (fderiv ℝ D.upperSpatialContinuation 0)) z
  let N:= -chartGradient G (originalCornerAmbientConormal D.frame (fderiv ℝ D.lowerSpatialContinuation 0)) z
  have L:=D.the_two_selected_native_outgoing_corner_axes_are_physically_future_and_past_null_for_the_actual_original_time_direction_and_have_strictly_positive_cross_pairing A.orientation
  cases b
  · let B:=H.horizonTimeReverse
    let v:=chartBackward p p (-N)
    have rd:(A.phase false).2=v:=by
      exact A.column false
    have e:B.flightEnergy (A.phase false)=0:=by
      change H.g p (A.phase false).2 (A.phase false).2=0
      rw [rd];simpa only [v,N,neg_neg] using L.2.1
    have f:B.flightDirection (A.phase false)<0:=by
      change H.g p (A.phase false).2 (-H.timeDirection p)<0
      rw [rd];simpa only [v,N,neg_neg,map_neg,neg_apply] using L.2.2.2.1.2
    obtain ⟨dom,path⟩:=H.reversing_the_time_orientation_of_the_original_metric_preserves_the_whole_signed_maximal_affine_domain_and_the_exact_same_true_physical_event_and_velocity_for_each_launch (A.phase false)
    obtain ⟨t,ht,a,ap,re⟩:=R
    have hi:t∈B.originalCenteredAffineDomain (A.phase false):=dom.symm ▸ ht
    exact sameRay_transports_actual_future_null_direction B _ w e f ⟨t,hi,a,ap,(path ht).trans re⟩
  · have rd:(A.phase true).2=chartBackward p p K:=by
      exact A.column true
    have e:H.flightEnergy (A.phase true)=0:=by
      change H.g p (A.phase true).2 (A.phase true).2=0
      rw [rd];exact L.1
    have f:H.flightDirection (A.phase true)<0:=by
      change H.g p (A.phase true).2 (H.timeDirection p)<0
      rw [rd];exact L.2.2.1.2
    exact sameRay_transports_actual_future_null_direction H _ w e f R

theorem ActualDoubleAxisMark.a_true_ordinary_sheet_arc_on_the_signed_corner_ray_reads_the_same_oriented_ordinary_generator_and_has_the_same_physical_normalization_for_every_transverse_observer
    [MeasurableSpace M][BorelSpace M]{H:ClassificationInput (M:=M) (S:=S)}
    {l:OriginalExteriorSideGerm (originalExteriorSideLabels H.outside)}
    (A:H.ActualDoubleAxisMark l)(b:Bool)(c:ℝ→M)(t:ℝ)
    (R:H.originalSameOrientedAffineGenerator (A.phase b) (c t,velocity c t)):
    let B:=if b then H else H.horizonTimeReverse
    c t∈B.Hplus → MDifferentiableAt RModel STModel c t → (∀ᶠ u in 𝓝 t,c u∈B.HplusClosed) →
    B.trueOrientedOrdinaryHorizonVelocity (c t) (velocity c t) ∧
      ∀k:TVec (c t),B.trueOrientedOrdinaryHorizonVelocity (c t) k →
       (∃a:ℝ,0<a ∧ velocity c t=a • k) ∧
       (∀U:TVec (c t), H.g (c t) k U≠0 →
         horizonObserverNormalize (H.g (c t)) (velocity c t) U=horizonObserverNormalize (H.g (c t)) k U) ∧
       B.originalSameOrientedAffineGenerator (c t,velocity c t) (c t,k):=by
  intro B ord md stay
  have cut:=A.either_actual_outgoing_axis_owns_its_fixed_physical_null_time_orientation_at_every_signed_flight_of_its_entire_true_maximal_ray b (c t,velocity c t) R
  have E:B.g (c t) (velocity c t) (velocity c t)=0:=cut.1
  have F:B.g (c t) (velocity c t) (B.timeDirection (c t))<0:=cut.2
  have nz:velocity c t≠0:=by intro h;rw [h,map_zero,zero_apply] at F;exact (lt_irrefl 0) F
  have dis:=B.the_node_at_any_native_time_of_a_nonzero_genuine_null_curve_lying_locally_in_the_original_horizon_has_the_actual_oriented_generator_mark_in_one_of_its_two_clock_directions c t md stay nz E
  have mark:B.trueOrientedOrdinaryHorizonVelocity (c t) (velocity c t):=by
    rcases dis with h|h
    · exact h
    · have rev:=h.2.1
      rw [map_neg,neg_apply,neg_lt_zero] at rev
      exact ((not_lt_of_ge F.le) rev).elim
  refine ⟨mark,?_⟩
  intro k mk
  obtain ⟨⟨a,ap,ak⟩,_,same⟩:=B.the_actual_future_null_velocities_of_all_horizon_arcs_through_the_same_ordinary_event_have_a_unique_observer_normalization_and_the_same_true_oriented_affine_phase_class (c t) ord (velocity c t) k mark mk
  refine ⟨⟨a,ap,ak⟩,?_,same⟩
  intro U hn
  have normscale(G:ChartBilinear)(v W:SpaceTimeModel)(m:ℝ)(hm:m≠0)(hn:G v W≠0):
      horizonObserverNormalize G (m • v) W=horizonObserverNormalize G v W:=by
    have o:G (m • v) W=m*(G v W):=congrArg (fun f:SpaceTimeModel →L[ℝ] ℝ=>f W) (G.map_smul m v)
    change (-1/(G (m • v) W)) • (m • v)=(-1/(G v W)) • v
    rw [o,smul_smul]
    congr 1
    field_simp
  exact (congrArg (fun v:TVec (c t)=>horizonObserverNormalize (H.g (c t)) v U) ak).trans (normscale (H.g (c t)) k U a ap.ne' hn)

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.ActualDoubleAxisMark.a_true_ordinary_sheet_arc_on_the_signed_corner_ray_reads_the_same_oriented_ordinary_generator_and_has_the_same_physical_normalization_for_every_transverse_observer
