import TOD6_OTHER_END_ACTUAL_C30R_THE_ORIGINAL_STATIONARY_ISOMETRY_COMMUTES_WITH_THE_WHOLE_TRUE_MAXIMAL_SIGNED_AFFINE_GEODESIC_AND_PRESERVES_ITS_OWN_DOMAIN_AND_PHYSICAL_VELOCITY_EXACTLY
import TOD6_OTHER_END_ACTUAL_C30R_THE_MAXIMAL_ACTUAL_GEODESIC_FROM_A_MATCHING_POSITIVELY_SCALED_ORIGINAL_PHASE_IS_THE_SAME_MAXIMAL_RAY_AT_EVERY_ONE_OF_ITS_ATTAINED_PARAMETERS_R2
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

open ClassificationInput in
theorem ClassificationInput.a_stationary_return_at_a_true_origin_with_multiplier_at_most_one_keeps_every_positive_iterate_on_the_original_closed_affine_segment_with_its_exact_new_time
    (H:ClassificationInput (M:=M) (S:=S))(z:M×SpaceTimeModel)(s a t:ℝ)(ap:0<a)(bound:a≤1)
    (ret:H.stationaryPhase s z=phaseScale a z)(ht:t∈H.originalCenteredAffineDomain z)(tp:0≤t):
    let γ:=fun r:ℝ=>(H.originalCenteredAffinePhase z r).1
    ∀n:ℕ,a^n*t∈H.originalCenteredAffineDomain z ∧ a^n*t∈Icc (0:ℝ) t ∧
      H.flow.eval (n*s) (γ t)=γ (a^n*t):=by
  intro γ
  let I:=H.originalCenteredAffineDomain z
  obtain ⟨P,pt⟩:=ht
  have ht':t∈I:=⟨P,pt⟩
  have zi:(0:ℝ)∈I:=⟨P,P.zero⟩
  have law:=H.the_original_maximal_centered_affine_geodesic_is_one_real_physical_phase_on_its_open_signed_parameter_interval_and_restricts_to_every_finite_true_geodesic_patch_with_that_initial_event_and_velocity z
  let w:=H.stationaryPhase s z
  have stat:=H.the_actual_stationary_isometry_commutes_at_every_attained_signed_affine_parameter_with_the_original_maximal_geodesic_and_preserves_its_entire_native_parameter_domain s z
  have start:=H.the_original_maximal_centered_affine_geodesic_is_one_real_physical_phase_on_its_open_signed_parameter_interval_and_restricts_to_every_finite_true_geodesic_patch_with_that_initial_event_and_velocity w
  have w0:(0:ℝ)∈H.originalCenteredAffineDomain w:=stat.1.symm ▸ zi
  have eq:H.originalCenteredAffinePhase w 0=phaseScale a z:=start.2.2.1.trans ret
  have step(r:ℝ)(hr:r∈Icc (0:ℝ) t):H.flow.eval s (γ r)=γ (a*r):=by
    have ii:r∈I:=law.2.1 0 zi t ht' hr
    have h0:0≤a*r:=mul_nonneg ap.le hr.1
    have ar:a*r≤r:=(mul_le_mul_of_nonneg_right bound hr.1).trans_eq (one_mul r)
    have ai:a*r∈I:=law.2.1 0 zi t ht' ⟨h0,ar.trans hr.2⟩
    have rem:=H.restarting_the_original_maximal_geodesic_at_an_attained_positively_rescaled_physical_phase_keeps_its_exact_event_and_velocity_for_every_signed_time_of_the_restarted_geodesic w z 0 a ap w0 eq (a*r) ai
    have tm:(a*r)/a+0=r:=by rw [add_zero,mul_div_cancel_left₀ r ap.ne']
    have ei:=rem.2
    rw [tm,stat.2 r ii] at ei
    exact congrArg Prod.fst ei
  intro n
  have nn:0≤a^n*t:=mul_nonneg (pow_nonneg ap.le _) tp
  have le:a^n*t≤t:=(mul_le_mul_of_nonneg_right (pow_le_one₀ ap.le bound) tp).trans_eq (one_mul t)
  refine ⟨law.2.1 0 zi t ht' ⟨nn,le⟩,⟨nn,le⟩,?_⟩
  clear nn le
  induction n with
  | zero=>simp [H.flow.zero]
  | succ n ih=>
    have st:a^n*t∈Icc (0:ℝ) t:=⟨mul_nonneg (pow_nonneg ap.le _) tp,(mul_le_mul_of_nonneg_right (pow_le_one₀ ap.le bound) tp).trans_eq (one_mul t)⟩
    have time:(↑(n+1):ℝ)*s=s+n*s:=by push_cast;ring
    rw [time,H.flow.add,ih,step _ st,pow_succ];congr 1;ring
end
end EMClassification
#print axioms EMClassification.ClassificationInput.a_stationary_return_at_a_true_origin_with_multiplier_at_most_one_keeps_every_positive_iterate_on_the_original_closed_affine_segment_with_its_exact_new_time
