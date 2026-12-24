import TOD6_OTHER_END_ACTUAL_C30R_THE_BARE_ORIGINAL_ORDINARY_HORIZON_PHASE_CLASS_IS_INHABITED_BY_A_REAL_HORIZON_ARC_AND_OWNS_A_UNIQUE_OBSERVER_NORMALIZED_PHYSICAL_GENERATOR_INDEPENDENT_OF_ANY_SMOOTH_TIME_DIRECTION_R5

import TOD6_OTHER_END_ACTUAL_TWO_GENUINE_FUTURE_TIMELIKE_OBSERVERS_TEST_THE_SAME_ORIGINAL_CAUSAL_TIME_ORIENTATION_FOR_EVERY_VECTOR_IN_THE_CLOSED_LIGHT_CONE_R2

import TOD6_OTHER_END_ACTUAL_C30R_THE_ACTUAL_STATIONARY_DIFFERENTIAL_ON_SPACETIME_PHASES_PRESERVES_REAL_ORIENTED_MAXIMAL_GENERATORS_AND_ANY_POSITIVE_RESCALE_AT_A_FIXED_PHYSICAL_EVENT_IS_ON_THE_SAME_ORIGINAL_GENERATOR

import TOD6_ACTUAL_TIME_REVERSE_HORIZON_AND_RAY_REGION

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
theorem reversing_the_orientation_and_reversing_the_stationary_time_preserves_the_genuine_full_physical_phase_translation
    (H:ClassificationInput (M:=M) (S:=S))(s:ℝ)(z:M×SpaceTimeModel):
    H.horizonTimeReverse.stationaryPhase (-s) z=H.stationaryPhase s z:=by
  change H.stationaryPhase (- -s) z=H.stationaryPhase s z
  rw [neg_neg]

theorem normalizing_either_native_clock_direction_of_a_genuine_ordinary_ray_by_any_future_observer_gives_a_positive_multiple_of_every_intrinsic_future_mark_and_the_same_original_affine_relation
    (H:ClassificationInput (M:=M) (S:=S))(p:M)(ord:p∈H.Hplus)(w v U:TVec p)
    (oriented:H.trueOrientedOrdinaryHorizonVelocity p w)
    (native:H.trueOrientedOrdinaryHorizonVelocity p v ∨ H.trueOrientedOrdinaryHorizonVelocity p (-v))
    (timelike:FutureTimelike H.g H.timeDirection p U):
    let n:=horizonObserverNormalize (H.g p) v U
    (∃a:ℝ,0<a ∧ n=a • w) ∧ H.originalSameOrientedAffineGenerator (p,n) (p,w) ∧
      n=horizonObserverNormalize (H.g p) w U ∧ H.g p n U= -1:=by
  intro n
  have wn:w≠0:=by
    intro h
    have d:=oriented.2.1
    rw [h,map_zero,zero_apply] at d;exact (lt_irrefl 0) d
  have obs:H.g p w U<0:=by
    have nz:H.g p w U≠0:=fun h=>(not_le_of_gt timelike.1)
      (actualLorentz_causalPerp_nonnegative H.g H.lorentz p w U wn oriented.1.le h)
    rcases lt_or_gt_of_ne nz with lt|gt
    · exact lt
    · have rev:H.g p (-w) (-w)≤0:=by simpa only [map_neg,neg_apply,neg_neg] using oriented.1.le
      have see:H.g p (-w) U<0:=by simpa only [map_neg,neg_apply,neg_lt_zero] using gt
      have no:=(H.the_true_future_causal_cone_test_for_a_nonzero_causal_vector_is_unchanged_when_the_given_future_timelike_observer_is_replaced_by_the_original_global_time_direction p (-w) U timelike rev see).2
      rw [map_neg,neg_apply,neg_lt_zero] at no
      exact ((not_lt_of_ge oriented.2.1.le) no).elim
  obtain ⟨d,dn,dv⟩:∃d:ℝ,d≠0 ∧ v=d • w:=by
    rcases native with forward|back
    · obtain ⟨⟨a,ap,eq⟩,_,_⟩:=H.the_actual_future_null_velocities_of_all_horizon_arcs_through_the_same_ordinary_event_have_a_unique_observer_normalization_and_the_same_true_oriented_affine_phase_class p ord v w forward oriented
      exact ⟨a,ap.ne',eq⟩
    · obtain ⟨⟨a,ap,eq⟩,_,_⟩:=H.the_actual_future_null_velocities_of_all_horizon_arcs_through_the_same_ordinary_event_have_a_unique_observer_normalization_and_the_same_true_oriented_affine_phase_class p ord (-v) w back oriented
      exact ⟨-a,neg_ne_zero.mpr ap.ne',by simpa only [neg_neg,neg_smul] using congrArg Neg.neg eq⟩
  let a:= -1/H.g p w U
  have ap:0<a:=div_pos_of_neg_of_neg (by norm_num) obs
  have eq:n=a • w:=by
    change (-1/H.g p v U) • v = a • w
    rw [dv,map_smul,smul_apply,smul_eq_mul,smul_smul]
    congr 1
    dsimp only [a]
    field_simp [dn,obs.ne]
  refine ⟨⟨a,ap,eq⟩,H.real_positive_initial_phase_scalings_and_the_true_stationary_differential_preserve_membership_in_the_same_original_oriented_maximal_affine_generator.1 _ _ a ap (Prod.ext rfl eq),eq,?_⟩
  rw [eq,map_smul,smul_apply,smul_eq_mul]
  exact div_mul_cancel₀ (-1:ℝ) obs.ne
end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.normalizing_either_native_clock_direction_of_a_genuine_ordinary_ray_by_any_future_observer_gives_a_positive_multiple_of_every_intrinsic_future_mark_and_the_same_original_affine_relation
