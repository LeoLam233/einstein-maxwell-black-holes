import TOD6_OTHER_END_ACTUAL_C30R_EVERY_ACTUAL_TANGENT_TO_AN_ORDINARY_PHYSICAL_HORIZON_ARC_LAUNCHES_THE_TRUE_MAXIMAL_AFFINE_GEODESIC_INSIDE_THE_ORIGINAL_CLOSED_HORIZON_ON_AN_OPEN_SIGNED_GERM_WITHOUT_GIVING_ITS_AFFINE_CLOCK_R5
import TOD6_OTHER_END_ACTUAL_C30R_AT_AN_ORDINARY_TRUE_FUTURE_FINITE_FACE_OF_THE_SAME_ACTUAL_SMOOTH_SECTION_EVEN_AN_AMBIENT_CAUSAL_TAIL_THAT_LEAVES_THE_HORIZON_CANNOT_RETURN_TO_THE_SECTION
import TOD6_OTHER_END_ACTUAL_C30R_THE_ORIGINAL_FUTURE_NULL_INITIAL_VELOCITY_RETAINS_ITS_ENERGY_AND_STRICT_PHYSICAL_ORIENTATION_ON_THE_ENTIRE_ACTUALLY_ATTAINED_SIGNED_MAXIMAL_AFFINE_INTERVAL_R3
import TOD6_OTHER_END_ACTUAL_C30R_TWO_ATTAINED_PARAMETERS_OF_THE_TRUE_MAXIMAL_ORIGINAL_NULL_RAY_PAY_THE_ACTUAL_FUTURE_CAUSAL_CLOSED_UNIT_SEGMENT_AND_BOTH_ENDPOINT_VELOCITIES_WITHOUT_ANY_GLOBAL_HORIZON_INVARIANCE_R2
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
theorem ClassificationInput.the_actual_future_null_ray_launched_along_any_ordinary_horizon_tangent_of_the_true_spacelike_finite_section_never_hits_the_ambient_closure_of_that_section_at_any_positive_attained_affine_time
    (H:ClassificationInput (M:=M) (S:=S)) (C:Set H.outside)
    (ac:∀x y:H.outside,x∈C→y∈C→CausalIn H.g H.timeDirection H.outside x y→x=y)
    (p:M)(k:TVec p)(ordinary:p∈H.Hplus)(K:Set M)(ρ:M→ℝ)
    (sm:ContMDiffAt STModel RModel ∞ ρ p)(zero:ρ p=0)
    (rep:∀ᶠ x in 𝓝 p,ρ x=0↔x∈K)(kernel:∀w:TVec p,w≠0→mfderiv STModel RModel ρ p w=0→0<H.g p w w)
    (sectionNear:∀ᶠ x in 𝓝 p,x∈K→x∈H.outside→x∈Subtype.val '' C)
    (kn:H.g p k k=0)(kf:H.g p k (H.timeDirection p)<0)
    (c:ℝ→M)(c0:c 0=p)(cc:ContinuousAt c 0)(stay:∀ᶠ t:ℝ in 𝓝 0,c t∈H.HplusClosed)
    (der:HasDerivAt (fun t:ℝ=>(extChartAt STModel p) (c t)) (chartForward p p k) 0)
    (b:ℝ)(bp:0<b)(att:b∈H.originalCenteredAffineDomain (p,k)):
    (H.originalCenteredAffinePhase (p,k) b).1∉closure (Subtype.val '' C):=by
  let z:M×SpaceTimeModel:=(p,k)
  let R:=H.originalCenteredAffinePhase z
  let γ:=fun t:ℝ=>(R ((b-0)*t+0)).1
  have nt:=H.every_genuine_velocity_of_a_true_horizon_arc_at_a_visible_ordinary_point_has_its_maximal_original_affine_geodesic_on_the_same_physical_null_sheet_for_all_sufficiently_small_signed_times p ordinary k c c0 cc stay der
  have iz:(0:ℝ)∈H.originalCenteredAffineDomain z:=nt.self_of_nhds.1
  have r0:R 0=z:=(H.the_original_maximal_centered_affine_geodesic_is_one_real_physical_phase_on_its_open_signed_parameter_interval_and_restricts_to_every_finite_true_geodesic_patch_with_that_initial_event_and_velocity z).2.2.1
  obtain ⟨en,ft⟩:=H.the_original_future_null_initial_velocity_stays_null_and_physically_future_at_every_signed_parameter_of_its_maximal_affine_geodesic z kn kf b att
  obtain ⟨g0,g1,cont,_,_,atR⟩:=H.every_finite_closed_piece_of_the_original_maximal_affine_ray_between_two_attained_parameters_is_a_true_physical_future_null_unit_segment_with_its_own_two_endpoint_velocities z 0 b bp iz att en ft
  have start:γ 0=p:=g0.trans (congrArg Prod.fst r0)
  have near:∀ᶠ t:ℝ in 𝓝 0,γ t∈H.HplusClosed:=by
    have hc:Continuous (fun t:ℝ=>(b-0)*t+0):=by fun_prop
    have h:Tendsto (fun t:ℝ=>(b-0)*t+0) (𝓝 0) (𝓝 0):=by simpa only [mul_zero,add_zero] using hc.tendsto (0:ℝ)
    exact (h.eventually nt).mono (fun _ a=>a.2)
  have a₀:=atR 0 (show (0:ℝ)∈Icc (0:ℝ) 1 from ⟨le_rfl,zero_le_one⟩)
  have out:=H.the_original_smooth_spacelike_section_at_its_true_ordinary_future_face_excludes_every_ambient_future_or_past_causal_return_of_its_initial_horizon_germ C ac γ (start.symm ▸ ordinary) K ρ (start.symm ▸ sm) (start.symm ▸ zero) (start.symm ▸ rep) (start.symm ▸ kernel) (start.symm ▸ sectionNear) a₀.1 cont near (fun t ht=>⟨(atR t (Ioo_subset_Icc_self ht)).1,(atR t (Ioo_subset_Icc_self ht)).2.2⟩) a₀.2.1 a₀.2.2.2
  rw [show γ 1=(R b).1 from g1] at out;exact out
end
end EMClassification
#print axioms EMClassification.ClassificationInput.the_actual_future_null_ray_launched_along_any_ordinary_horizon_tangent_of_the_true_spacelike_finite_section_never_hits_the_ambient_closure_of_that_section_at_any_positive_attained_affine_time
