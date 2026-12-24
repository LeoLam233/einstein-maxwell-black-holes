import TOD6_OTHER_END_ACTUAL_C30R_THE_ACTUAL_TRUE_SMOOTH_ORDINARY_FINITE_FACE_WITH_ITS_ORIGINAL_NULL_HORIZON_GERM_EXCLUDES_EVERY_NONZERO_SIGNED_PROJECTIVE_RETURN_OF_THE_SAME_MAXIMAL_AFFINE_PHASE_R4
import TOD6_OTHER_END_ACTUAL_C30R_EVERY_ACTUAL_TANGENT_TO_AN_ORDINARY_PHYSICAL_HORIZON_ARC_LAUNCHES_THE_TRUE_MAXIMAL_AFFINE_GEODESIC_INSIDE_THE_ORIGINAL_CLOSED_HORIZON_ON_AN_OPEN_SIGNED_GERM_WITHOUT_GIVING_ITS_AFFINE_CLOCK_R5
import TOD6_OTHER_END_ACTUAL_C30R_REVERSING_THE_TIME_ORIENTATION_AND_THE_KILLING_FIELD_OF_THE_ORIGINAL_SPACETIME_PRESERVES_THE_EXACT_MAXIMAL_AFFINE_PARAMETER_DOMAIN_AND_EVERY_PHYSICAL_EVENT_AND_VELOCITY_R2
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

omit [IsManifold STModel ∞ M] in
theorem reversing_the_time_direction_on_the_very_same_exterior_preserves_acausality_of_the_same_section_with_exactly_the_same_ambient_image
    (g:MetricField M)(v:(p:M)→TVec p)(A B:Set M)(eq:B=A)(C:Set A)
    (ac:∀x y:A,x∈C→y∈C→CausalIn g v A x y→x=y):
    ∃ Q:Set B,Subtype.val '' Q=Subtype.val '' C ∧ ∀x y:B,x∈Q→y∈Q→CausalIn g (fun p=> -v p) B x y→x=y:=by
  subst B
  exact ⟨C,rfl,fun x y hx hy link=>(ac y x hy hx ((horizon_actual_causalIn_reverse_iff g v y x).mp link)).symm⟩

theorem ClassificationInput.the_same_original_past_finite_edge_and_a_true_outgoing_past_null_tangent_have_no_nontrivial_signed_projective_returns_on_the_original_maximal_physical_geodesic
    (H:ClassificationInput (M:=M) (S:=S))(C:Set H.outside)
    (ac:∀x y:H.outside,x∈C→y∈C→CausalIn H.g H.timeDirection H.outside x y→x=y)
    (p:M)(k:TVec p)(ordinary:p∈H.Hminus)(inCl:p∈closure (Subtype.val '' C))
    (K:Set M)(ρ:M→ℝ)(sm:ContMDiffAt STModel RModel ∞ ρ p)(zero:ρ p=0)
    (rep:∀ᶠ x in 𝓝 p,ρ x=0↔x∈K)(kernel:∀w:TVec p,w≠0→mfderiv STModel RModel ρ p w=0→0<H.g p w w)
    (sectionNear:∀ᶠ x in 𝓝 p,x∈K→x∈H.outside→x∈Subtype.val '' C)
    (kn:H.g p k k=0)(kf:0<H.g p k (H.timeDirection p))
    (c:ℝ→M)(c0:c 0=p)(cc:ContinuousAt c 0)(stay:∀ᶠ t:ℝ in 𝓝 0,c t∈H.HminusClosed)
    (der:HasDerivAt (fun t:ℝ=>(extChartAt STModel p) (c t)) (chartForward p p k) 0):
    ∀u∈H.originalCenteredAffineDomain (p,k),∀d:ℝ,0<d→H.originalCenteredAffinePhase (p,k) u=phaseScale d (p,k)→u=0:=by
  let B:=H.horizonTimeReverse
  obtain ⟨Q,same,acq⟩:=reversing_the_time_direction_on_the_very_same_exterior_preserves_acausality_of_the_same_section_with_exactly_the_same_ambient_image H.g H.timeDirection H.outside B.outside H.horizonTimeReverse_outside C ac
  have oo:p∈B.Hplus:=by
    change p∈B.HplusClosed ∧ p∈chronoFuture B.g B.timeDirection B.saturatedEnd
    rw [H.horizonTimeReverse_future_horizon,H.horizonTimeReverse_chronoFuture]
    exact ordinary
  have st:∀ᶠ t:ℝ in 𝓝 0,c t∈B.HplusClosed:=by simpa only [B,H.horizonTimeReverse_future_horizon] using stay
  have germ:=B.every_genuine_velocity_of_a_true_horizon_arc_at_a_visible_ordinary_point_has_its_maximal_original_affine_geodesic_on_the_same_physical_null_sheet_for_all_sufficiently_small_signed_times p oo k c c0 cc st der
  have sq:∀ᶠ x in 𝓝 p,x∈K→x∈B.outside→x∈Subtype.val '' Q:=by rw [same,H.horizonTimeReverse_outside];exact sectionNear
  have fut:B.g p k (B.timeDirection p)<0:=by change H.g p k (-H.timeDirection p)<0;simpa only [map_neg,neg_lt_zero] using kf
  have excl:=B.the_actual_ordinary_future_zero_edge_has_no_nontrivial_projective_self_return_anywhere_on_its_true_signed_maximal_original_affine_geodesic Q acq p k oo (same.symm ▸ inCl) K ρ sm zero rep kernel sq kn fut (germ.mono fun _ h=>h.2)
  obtain ⟨dom,paths⟩:=H.reversing_the_time_orientation_of_the_original_metric_preserves_the_whole_signed_maximal_affine_domain_and_the_exact_same_true_physical_event_and_velocity_for_each_launch (p,k)
  intro u hu d dp hit
  exact excl u (dom.symm ▸ hu) d dp ((paths hu).trans hit)
end
end EMClassification
#print axioms EMClassification.ClassificationInput.the_same_original_past_finite_edge_and_a_true_outgoing_past_null_tangent_have_no_nontrivial_signed_projective_returns_on_the_original_maximal_physical_geodesic
