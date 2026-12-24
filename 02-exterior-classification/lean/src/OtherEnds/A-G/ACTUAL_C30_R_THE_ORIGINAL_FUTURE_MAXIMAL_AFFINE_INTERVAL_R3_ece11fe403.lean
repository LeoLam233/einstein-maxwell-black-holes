import TOD6_OTHER_END_ACTUAL_C30R_EVERY_ORIGINAL_NULL_GEODESIC_SEGMENT_PRESERVES_THE_NONZERO_SIGN_OF_ITS_PHYSICAL_TIME_PAIRING_IN_BOTH_ORIENTATIONS_R2
import TOD6_OTHER_END_ACTUAL_C30R_EVERY_ORIGINAL_NULL_PHASE_OWNS_ONE_MAXIMAL_OPEN_INTERVAL_AND_ONE_ACTUAL_AFFINE_GEODESIC_GLUE_WITHOUT_ASSUMING_GEODESIC_COMPLETENESS_R3
import RAY_ACTUAL_SHORTER_RELATIONS_R3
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

open ClassificationInput

theorem ClassificationInput.the_original_future_null_initial_velocity_stays_null_and_physically_future_at_every_signed_parameter_of_its_maximal_affine_geodesic
    (H:ClassificationInput (M:=M) (S:=S))(z:M×SpaceTimeModel)
    (energy:H.flightEnergy z=0)(forward:H.flightDirection z<0):
    ∀t∈H.originalCenteredAffineDomain z,H.flightEnergy (H.originalCenteredAffinePhase z t)=0 ∧ H.flightDirection (H.originalCenteredAffinePhase z t)<0:=by
  let R:=H.originalCenteredAffinePhase z
  let I:=H.originalCenteredAffineDomain z
  obtain ⟨_,iv,at0,_,geo⟩:=H.the_original_maximal_centered_affine_geodesic_is_one_real_physical_phase_on_its_open_signed_parameter_interval_and_restricts_to_every_finite_true_geodesic_patch_with_that_initial_event_and_velocity z
  intro t ht
  by_cases tz:t=0
  · rw [tz,at0];exact ⟨energy,forward⟩
  have iz:(0:ℝ)∈I:=by obtain ⟨P,_⟩:=ht;exact ⟨P,P.zero⟩
  let a:= -t
  have an:a≠0:=neg_ne_zero.mpr tz
  let c:=fun r:ℝ=>phaseScale a (R (a*r+t))
  have gc(r:ℝ)(hr:r∈Icc (0:ℝ) 1):H.GeoAt c r:=by
    have ints:a*r+t∈I:=by
      rcases le_total t 0 with m|m
      · exact iv t ht 0 iz ⟨by dsimp [a];nlinarith [mul_nonneg (neg_nonneg.mpr m) hr.1],by dsimp [a];nlinarith [mul_nonneg (neg_nonneg.mpr m) (sub_nonneg.mpr hr.2)]⟩
      · exact iv 0 iz t ht ⟨by dsimp [a];nlinarith [mul_nonneg m (sub_nonneg.mpr hr.2)],by dsimp [a];nlinarith [mul_nonneg m hr.1]⟩
    have step:H.GeoAt (fun w:ℝ=>R (w+t)) (a*r):=(geo _ ints).shift
    exact step.affine_scale
  have e(v:M×SpaceTimeModel):H.flightEnergy (phaseScale a v)=a*(a*H.flightEnergy v):=by
    let B:ChartBilinear:=H.g v.1
    change B (a • v.2) (a • v.2)=a*(a*B v.2 v.2)
    rw [B.map_smul]
    change a*((B v.2) (a • v.2))=a*(a*(B v.2 v.2))
    rw [(B v.2).map_smul];rfl
  have d(v:M×SpaceTimeModel):H.flightDirection (phaseScale a v)=a*H.flightDirection v:=by
    let B:ChartBilinear:=H.g v.1
    let T:SpaceTimeModel:=H.timeDirection v.1
    change B (a • v.2) T=a*(B v.2 T)
    rw [B.map_smul];rfl
  have c0:c 0=phaseScale a (R t):=by simp only [c,mul_zero,zero_add]
  have c1:c 1=phaseScale a z:=by change phaseScale a (R (a*1+t))=_;rw [show a*1+t=0 by dsimp [a];ring,show R 0=z from at0]
  have eo:H.flightEnergy (c 1)=0:=by rw [c1,e,energy];ring
  have no:H.flightDirection (c 1)≠0:=by rw [c1,d];exact mul_ne_zero an (ne_of_lt forward)
  obtain ⟨el,pos⟩:=actual_null_flight_preserves_the_strict_orientation_of_the_original_time_covector_in_either_time_direction gc zero_le_one eo no 0 ⟨le_rfl,zero_le_one⟩
  rw [c0,e] at el
  rw [c0,c1,d,d] at pos
  refine ⟨?_,?_⟩
  · exact (mul_eq_zero.mp ((mul_eq_zero.mp el).resolve_left an)).resolve_left an
  · by_contra neg
    have non:0≤H.flightDirection (R t):=le_of_not_gt neg
    have bad:(a*a)*(H.flightDirection (R t)*H.flightDirection z)≤0:=mul_nonpos_of_nonneg_of_nonpos (mul_self_nonneg _) (mul_nonpos_of_nonneg_of_nonpos non forward.le)
    nlinarith only [bad,pos]
end
end EMClassification
#print axioms EMClassification.ClassificationInput.the_original_future_null_initial_velocity_stays_null_and_physically_future_at_every_signed_parameter_of_its_maximal_affine_geodesic
