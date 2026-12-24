import TOD6_OTHER_END_ACTUAL_C30R_EVERY_ORIGINAL_NULL_PHASE_OWNS_ONE_MAXIMAL_OPEN_INTERVAL_AND_ONE_ACTUAL_AFFINE_GEODESIC_GLUE_WITHOUT_ASSUMING_GEODESIC_COMPLETENESS_R3
import TOD6_HORIZON_GENERATOR_ACTUAL_CANONICAL_EXP_PHASE_R3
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

theorem ClassificationInput.the_actual_canonical_physical_exponential_at_any_attained_signed_scalar_multiple_of_the_original_initial_velocity_is_the_same_true_maximal_affine_phase_with_its_velocity_scaled_by_that_very_scalar
    (H:ClassificationInput (M:=M) (S:=S))(z:M×SpaceTimeModel)(t:ℝ)(ht:t∈H.originalCenteredAffineDomain z):
    H.actualExpPhase (phaseScale t z)=phaseScale t (H.originalCenteredAffinePhase z t) ∧
       H.actualExpBase (z.1,t • z.2)=(H.originalCenteredAffinePhase z t).1:=by
  let R:=H.originalCenteredAffinePhase z
  obtain ⟨_,conv,origin,_,geo⟩:=H.the_original_maximal_centered_affine_geodesic_is_one_real_physical_phase_on_its_open_signed_parameter_interval_and_restricts_to_every_finite_true_geodesic_patch_with_that_initial_event_and_velocity z
  have big:t∈H.originalCenteredAffineDomain z:=ht
  obtain ⟨P,_⟩:=ht
  have at0:(0:ℝ)∈H.originalCenteredAffineDomain z:=⟨P,P.zero⟩
  have cover(r:ℝ)(hr:r∈Icc (0:ℝ) 1):t*r∈H.originalCenteredAffineDomain z:=by
    rcases le_total 0 t with pos|neg
    · apply conv _ at0 _ big
      exact ⟨mul_nonneg pos hr.1,by simpa only [mul_one] using mul_le_mul_of_nonneg_left hr.2 pos⟩
    · apply conv _ big _ at0
      exact ⟨by simpa only [mul_one] using mul_le_mul_of_nonpos_left hr.2 neg,mul_nonpos_of_nonpos_of_nonneg neg hr.1⟩
  have F:H.Flight 1 (phaseScale t z) (phaseScale t (R t)):=by
    refine ⟨zero_le_one,fun u:ℝ=>phaseScale t (R (t*u)),?_,?_,fun u hu=>(geo _ (cover u hu)).affine_scale⟩
    · simp only [mul_zero,show R 0=z from origin]
    · simp only [mul_one]
  have eq:=H.actualExpPhase_eq_of_true_flight F
  refine ⟨eq,?_⟩
  have ev:=congrArg (fun u:M×SpaceTimeModel=>u.1) eq
  exact ev
end
end EMClassification
#print axioms EMClassification.ClassificationInput.the_actual_canonical_physical_exponential_at_any_attained_signed_scalar_multiple_of_the_original_initial_velocity_is_the_same_true_maximal_affine_phase_with_its_velocity_scaled_by_that_very_scalar
