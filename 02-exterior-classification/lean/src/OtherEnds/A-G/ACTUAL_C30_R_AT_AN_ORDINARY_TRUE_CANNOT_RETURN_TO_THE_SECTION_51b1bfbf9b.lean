import TOD6_OTHER_END_ACTUAL_C30R_THE_FUTURE_ORIGINAL_FINITE_SECTION_INWARD_SECANT_NEEDS_ONLY_THE_INITIAL_GERM_OF_THE_TRUE_ORDINARY_HORIZON_AND_THE_REMAINING_AMBIENT_CAUSAL_SEGMENT
import TOD6_OTHER_END_ACTUAL_NO_TWO_PROJECTED_ENDPOINTS_OF_THE_SAME_ACAUSAL_FINITE_SECTION_EVEN_IF_COINCIDENT_CAN_BE_JOINED_BY_A_NONTRIVIAL_FUTURE_GENERATOR_WITH_AN_ACTUAL_POSITIVE_PAIRING_INWARD_ARC_R5
import TOD6_OTHER_END_ACTUAL_ON_THE_ACTUAL_SPACELIKE_FINITE_FACE_EVERY_KERNEL_VECTOR_OF_ITS_OWN_ORIGINAL_AMBIENT_DEFINING_FUNCTION_IS_REALIZED_BY_A_GENUINE_SPACETIME_SECTION_ARC_WITH_THE_EXACT_ORIGINAL_VELOCITY_R6
import TOD6_OTHER_END_ACTUAL_THE_TRUE_SMOOTH_SPACELIKE_FINITE_SECTION_ITSELF_GIVES_A_SINGLE_INWARD_TANGENT_WITH_POSITIVE_PHYSICAL_PAIRING_TO_BOTH_REAL_OUTGOING_CORNER_GENERATORS_AND_AN_EXPLICIT_DIRECTION_AT_AN_ORDINARY_FACE_R2
import TOD6_OTHER_END_ACTUAL_CHRONOLOGICAL_POINTS_STRICTLY_BETWEEN_THE_TWO_ORIGINAL_CLOSED_HORIZON_FACES_BELONG_TO_THE_ACTUAL_DOC_AND_ONE_VISIBLE_FACE_ALONE_GIVES_THE_LOCAL_ONE_SIDED_VERSION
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

theorem ClassificationInput.the_original_smooth_spacelike_section_at_its_true_ordinary_future_face_excludes_every_ambient_future_or_past_causal_return_of_its_initial_horizon_germ
    (H:ClassificationInput (M:=M) (S:=S)) (C:Set H.outside)
    (ac:∀x y:H.outside,x∈C→y∈C→CausalIn H.g H.timeDirection H.outside x y→x=y)
    (γ:ℝ→M)(hp:γ 0∈H.Hplus) (K:Set M) (ρ:M→ℝ)
    (sm:ContMDiffAt STModel RModel ∞ ρ (γ 0)) (zero:ρ (γ 0)=0) (rep:∀ᶠ x in 𝓝 (γ 0),ρ x=0↔x∈K)
    (kernel:∀w:TVec (γ 0),w≠0→mfderiv STModel RModel ρ (γ 0) w=0→0<H.g (γ 0) w w)
    (sectionNear:∀ᶠ x in 𝓝 (γ 0),x∈K→x∈H.outside→x∈Subtype.val '' C)
    (gd:MDifferentiableAt RModel STModel γ 0) (gc:ContinuousOn γ (Icc (0:ℝ) 1))
    (germ:∀ᶠ t:ℝ in 𝓝 0,γ t∈H.HplusClosed)
    (ray:∀t∈Ioo (0:ℝ) 1,MDifferentiableAt RModel STModel γ t ∧ FutureCausal H.g H.timeDirection (γ t) (velocity γ t))
    (null:H.g (γ 0) (velocity γ 0) (velocity γ 0)=0)
    (future:H.g (γ 0) (velocity γ 0) (H.timeDirection (γ 0))<0):
    γ 1∉closure (Subtype.val '' C):=by
  let p:=γ 0
  let k:=velocity γ 0
  let n:TVec p→L[ℝ]ℝ:=mfderiv STModel RModel ρ p
  have kn:k≠0:=by intro e;change H.g p k (H.timeDirection p)<0 at future;rw [e,map_zero,zero_apply] at future;exact (lt_irrefl _ future)
  have cross:n k≠0:=by intro eq;exact (ne_of_gt (kernel k kn eq)) null
  let W:TVec p:=(-(H.timeDirection p))+(n (H.timeDirection p)/n k) • k
  obtain ⟨nw,into⟩:=H.the_same_actual_finite_section_covector_has_an_explicit_ordinary_inward_tangent_of_positive_pairing_with_its_true_future_null_generator p n k null future cross
  obtain ⟨u,up,us,j,ck⟩:=a_true_ambient_finite_section_with_regular_defining_function_realizes_each_physical_vector_in_its_kernel_by_an_original_smooth_arc_of_the_very_same_section p K ρ W k sm zero rep nw cross
  have ut:Tendsto u (𝓝[>] (0:ℝ)) (𝓝 p):=by
    have t:Tendsto u (𝓝[>] (0:ℝ)) (𝓝 (u 0)):=us.continuousAt.continuousWithinAt
    rw [up] at t;exact t
  obtain ⟨_,_,_,HP,_⟩:=H.points_strictly_between_actual_closed_past_and_future_horizons_are_in_the_genuine_DOC_and_one_visible_ordinary_face_gives_its_corresponding_local_version
  apply H.at_a_true_future_finite_horizon_edge_the_first_variation_excludes_a_return_using_only_the_initial_horizon_germ_and_the_original_ambient_causal_tail C ac γ u up W (us.mdifferentiableAt (by simp)) j gd gc ray null future into {t | γ t∈H.HplusClosed} germ
  filter_upwards [ck.filter_mono nhdsWithin_le_nhds,ut.eventually sectionNear,ut.eventually (HP (γ 0) hp)] with t actual capture vis
  rintro ⟨a,_,ha,ch⟩
  exact capture actual (vis ⟨γ a,ha,ch⟩)
end
end EMClassification
#print axioms EMClassification.ClassificationInput.the_original_smooth_spacelike_section_at_its_true_ordinary_future_face_excludes_every_ambient_future_or_past_causal_return_of_its_initial_horizon_germ
