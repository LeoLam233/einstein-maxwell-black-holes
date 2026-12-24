import TOD6_OTHER_END_ACTUAL_C30R_EVERY_ORIGINAL_FINITE_PHYSICAL_GEODESIC_SEGMENT_CAN_BE_RECENTERED_AND_POSITIVELY_RESCALED_WITH_THE_EXACT_TRANSFORMED_DOMAIN_EVENT_AND_VELOCITY_R2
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
theorem ClassificationInput.an_attained_positively_scaled_native_phase_reaches_the_original_launch_with_its_exact_inverse_velocity_multiplier_and_signed_return_time
    (H:ClassificationInput (M:=M) (S:=S)) (z w:M×SpaceTimeModel)(t d:ℝ) (dp:0<d)
    (ht:t∈H.originalCenteredAffineDomain z) (hit:H.originalCenteredAffinePhase z t=phaseScale d w):
    -t*d∈H.originalCenteredAffineDomain w ∧ H.originalCenteredAffinePhase w (-t*d)=phaseScale d⁻¹ z:=by
  obtain ⟨P,pt⟩:=ht
  have orig:=H.the_original_maximal_centered_affine_geodesic_is_one_real_physical_phase_on_its_open_signed_parameter_interval_and_restricts_to_every_finite_true_geodesic_patch_with_that_initial_event_and_velocity z
  have wlaw:=H.the_original_maximal_centered_affine_geodesic_is_one_real_physical_phase_on_its_open_signed_parameter_interval_and_restricts_to_every_finite_true_geodesic_patch_with_that_initial_event_and_velocity w
  let e:=d⁻¹
  let A:=(P.lo-t)/e
  let B:=(P.hi-t)/e
  let c:=fun v:ℝ=>phaseScale e (P.path (e*(v-0)+t))
  obtain ⟨ord,cs,value,geo⟩:=H.the_actual_physical_geodesic_on_a_signed_open_interval_pays_its_own_positive_affine_time_change_through_any_preassigned_original_event P.path P.lo P.hi t 0 e (inv_pos.mpr dp) P.geo
  have band(v:ℝ)(hv:v∈Ioo P.lo P.hi):(v-t)/e∈Ioo A B:=by simpa only [add_zero] using (ord v).mp hv
  have zero:(0:ℝ)∈Ioo A B:=by simpa only [sub_self,zero_div] using band t pt
  have path:P.path t=phaseScale d w:=(orig.2.2.2.1 P pt).symm.trans hit
  have inv:phaseScale e (phaseScale d w)=w:=by
    refine Prod.ext (by rfl) ?_
    change d⁻¹ • (d • w.2)=w.2
    rw [smul_smul,inv_mul_cancel₀ dp.ne',one_smul]
  have start:c 0=w:=cs.trans ((congrArg _ path).trans inv)
  have gc:∀v∈Ioo A B,H.GeoAt c v:=by simpa only [add_zero] using geo
  let Q:H.OriginalAffineCenteredNativePatch w:=⟨A,B,zero,c,start,gc⟩
  have at0:(0-t)/e= -t*d:=by dsimp [e];rw [zero_sub,div_eq_mul_inv,inv_inv]
  have covers:-t*d∈Ioo Q.lo Q.hi:=at0 ▸ band 0 P.zero
  refine ⟨⟨Q,covers⟩,(wlaw.2.2.2.1 Q covers).trans ?_⟩
  change c (-t*d)=phaseScale e z
  have v:c ((0-t)/e)=phaseScale e (P.path 0):=by simpa only [add_zero] using value 0
  rw [at0,P.start] at v;exact v
end
end EMClassification
#print axioms EMClassification.ClassificationInput.an_attained_positively_scaled_native_phase_reaches_the_original_launch_with_its_exact_inverse_velocity_multiplier_and_signed_return_time
