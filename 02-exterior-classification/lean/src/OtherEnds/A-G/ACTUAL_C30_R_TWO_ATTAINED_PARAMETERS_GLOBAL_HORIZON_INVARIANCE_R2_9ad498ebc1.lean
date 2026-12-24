import TOD6_OTHER_END_ACTUAL_C30R_EVERY_ORIGINAL_NULL_PHASE_OWNS_ONE_MAXIMAL_OPEN_INTERVAL_AND_ONE_ACTUAL_AFFINE_GEODESIC_GLUE_WITHOUT_ASSUMING_GEODESIC_COMPLETENESS_R3
import RAY_ACTUAL_FLIGHT_IN_CAUSAL_R3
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

open ClassificationInput in
theorem ClassificationInput.every_finite_closed_piece_of_the_original_maximal_affine_ray_between_two_attained_parameters_is_a_true_physical_future_null_unit_segment_with_its_own_two_endpoint_velocities
    (H:ClassificationInput (M:=M) (S:=S))(z:M×SpaceTimeModel)(a b:ℝ)(ab:a<b)
    (ha:a∈H.originalCenteredAffineDomain z)(hb:b∈H.originalCenteredAffineDomain z):
    let R:=H.originalCenteredAffinePhase z
    let γ:=fun t:ℝ=>(R ((b-a)*t+a)).1
    H.flightEnergy (R b)=0→H.flightDirection (R b)<0→
      γ 0=(R a).1 ∧ γ 1=(R b).1 ∧ ContinuousOn γ (Icc (0:ℝ) 1) ∧
      velocity γ 0=(b-a) • (R a).2 ∧ velocity γ 1=(b-a) • (R b).2 ∧
      ∀r∈Icc (0:ℝ) 1,MDifferentiableAt RModel STModel γ r ∧
        H.g (γ r) (velocity γ r) (velocity γ r)=0 ∧ FutureCausal H.g H.timeDirection (γ r) (velocity γ r):=by
  intro R γ en future
  let D:=b-a
  let c:=fun t:ℝ=>phaseScale D (R (D*t+a))
  have d0:0<D:=sub_pos.mpr ab
  have ra:D*0+a=a:=by ring
  have rb:D*1+a=b:=by dsimp [D];ring
  obtain ⟨_,seg,_,_,geo⟩:=H.the_original_maximal_centered_affine_geodesic_is_one_real_physical_phase_on_its_open_signed_parameter_interval_and_restricts_to_every_finite_true_geodesic_patch_with_that_initial_event_and_velocity z
  have gc(r:ℝ)(hr:r∈Icc (0:ℝ) 1):H.GeoAt c r:=by
    have p:D*r+a∈Icc a b:=⟨by linarith [mul_nonneg d0.le hr.1],by linarith [mul_le_mul_of_nonneg_left hr.2 d0.le]⟩
    have step:H.GeoAt (fun v:ℝ=>R (v+a)) (D*r):=(geo _ (seg _ ha _ hb p)).shift
    exact step.affine_scale
  have endE:H.flightEnergy (c 1)=0:=by
    change H.g (R (D*1+a)).1 (D • (R (D*1+a)).2) (D • (R (D*1+a)).2)=0
    change H.g (R b).1 (R b).2 (R b).2=0 at en
    rw [rb]
    let B:ChartBilinear:=H.g (R b).1
    let v:SpaceTimeModel:=(R b).2
    have hn:B v v=0:=en
    change B (D • v) (D • v)=0
    rw [B.map_smul];change D*((B v) (D • v))=0
    rw [(B v).map_smul];change D*(D*(B v v))=0
    rw [hn,mul_zero,mul_zero]
  have endT:H.flightDirection (c 1)<0:=by
    change H.g (R (D*1+a)).1 (D • (R (D*1+a)).2) (H.timeDirection (R (D*1+a)).1)<0
    rw [rb]
    let B:ChartBilinear:=H.g (R b).1
    let v:SpaceTimeModel:=(R b).2
    let T:SpaceTimeModel:=H.timeDirection (R b).1
    change B (D • v) T<0
    rw [B.map_smul];change D*(B v T)<0
    exact mul_neg_of_pos_of_neg d0 future
  have dir:=future_null_on_flight gc zero_le_one endE endT
  have start:(0:ℝ)∈Icc (0:ℝ) 1:=⟨le_rfl,zero_le_one⟩
  have endp:(1:ℝ)∈Icc (0:ℝ) 1:=⟨zero_le_one,le_rfl⟩
  have vel(r:ℝ)(hr:r∈Icc (0:ℝ) 1):velocity γ r=D • (R (D*r+a)).2:=(gc r hr).physical_jet.2
  refine ⟨by change (R (D*0+a)).1=_;rw [ra],by change (R (D*1+a)).1=_;rw [rb],
    fun r hr=>(gc r hr).physical_jet.1.continuousAt.continuousWithinAt,?_,?_,?_⟩
  · simpa only [ra] using vel 0 start
  · simpa only [rb] using vel 1 endp
  · intro r hr;refine ⟨(gc r hr).physical_jet.1,?_,?_⟩
    · rw [vel r hr];exact (energy_constant_on_flight gc hr).trans endE
    · rw [vel r hr];exact dir r hr
end
end EMClassification
#print axioms EMClassification.ClassificationInput.every_finite_closed_piece_of_the_original_maximal_affine_ray_between_two_attained_parameters_is_a_true_physical_future_null_unit_segment_with_its_own_two_endpoint_velocities
