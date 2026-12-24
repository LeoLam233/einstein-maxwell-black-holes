import TOD6_OTHER_END_ACTUAL_C30R_TWO_ATTAINED_PARAMETERS_OF_THE_TRUE_MAXIMAL_ORIGINAL_NULL_RAY_PAY_THE_ACTUAL_FUTURE_CAUSAL_CLOSED_UNIT_SEGMENT_AND_BOTH_ENDPOINT_VELOCITIES_WITHOUT_ANY_GLOBAL_HORIZON_INVARIANCE_R2
import TOD6_OTHER_END_ACTUAL_C30R_AT_AN_ORDINARY_TRUE_FUTURE_FINITE_FACE_OF_THE_SAME_ACTUAL_SMOOTH_SECTION_EVEN_AN_AMBIENT_CAUSAL_TAIL_THAT_LEAVES_THE_HORIZON_CANNOT_RETURN_TO_THE_SECTION
import TOD6_OTHER_END_ACTUAL_C30R_THE_MAXIMAL_ACTUAL_GEODESIC_FROM_A_MATCHING_POSITIVELY_SCALED_ORIGINAL_PHASE_IS_THE_SAME_MAXIMAL_RAY_AT_EVERY_ONE_OF_ITS_ATTAINED_PARAMETERS_R2
import TOD6_OTHER_END_ACTUAL_C30R_THE_ORIGINAL_AFFINE_GEODESIC_DOMAIN_FROM_EVERY_PHYSICAL_INITIAL_PHASE_CONTAINS_A_TRUE_POSITIVE_WIDTH_ABOUT_ZERO_BY_THE_ACTUAL_METRIC_IVP_R4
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

theorem ClassificationInput.the_actual_ordinary_future_zero_edge_has_no_nontrivial_projective_self_return_anywhere_on_its_true_signed_maximal_original_affine_geodesic
    (H:ClassificationInput (M:=M) (S:=S)) (C:Set H.outside)
    (ac:∀x y:H.outside,x∈C→y∈C→CausalIn H.g H.timeDirection H.outside x y→x=y)
    (p:M)(k:TVec p)(ordinary:p∈H.Hplus)(inCl:p∈closure (Subtype.val '' C))
    (K:Set M)(ρ:M→ℝ)(sm:ContMDiffAt STModel RModel ∞ ρ p)(zero:ρ p=0)
    (rep:∀ᶠ x in 𝓝 p,ρ x=0↔x∈K)(kernel:∀w:TVec p,w≠0→mfderiv STModel RModel ρ p w=0→0<H.g p w w)
    (sectionNear:∀ᶠ x in 𝓝 p,x∈K→x∈H.outside→x∈Subtype.val '' C)
    (kn:H.g p k k=0)(kf:H.g p k (H.timeDirection p)<0)
    (native:∀ᶠ t:ℝ in 𝓝 0,(H.originalCenteredAffinePhase (p,k) t).1∈H.HplusClosed):
    ∀u∈H.originalCenteredAffineDomain (p,k),∀d:ℝ,0<d →
      H.originalCenteredAffinePhase (p,k) u=phaseScale d (p,k)→u=0:=by
  let z:M×SpaceTimeModel:=(p,k)
  let I:=H.originalCenteredAffineDomain z
  let R:=H.originalCenteredAffinePhase z
  have law:=H.the_original_maximal_centered_affine_geodesic_is_one_real_physical_phase_on_its_open_signed_parameter_interval_and_restricts_to_every_finite_true_geodesic_patch_with_that_initial_event_and_velocity z
  obtain ⟨δ,dp,band⟩:=H.the_true_maximal_affine_parameter_interval_from_every_original_spacetime_event_and_tangent_contains_a_genuine_two_sided_initial_interval_from_the_actual_metric_equation_without_an_affine_completeness_hypothesis p k
  have zi:(0:ℝ)∈I:=band ⟨neg_lt_zero.mpr dp,dp⟩
  have ze:R 0=phaseScale 1 z:=by
    rw [show R 0=z from law.2.2.1];change (p,k)=(p,(1:ℝ) • k);rw [one_smul]
  have noLoop(a b A B:ℝ)(lt:a<b)(aI:a∈I)(bI:b∈I)(ap:0<A)(bp:0<B)
      (atA:R a=phaseScale A z)(atB:R b=phaseScale B z):False:=by
    let γ:=fun t:ℝ=>(R ((b-a)*t+a)).1
    have en:H.flightEnergy (R b)=0:=by
      rw [atB];change H.g p (B • k) (B • k)=0
      rw [map_smul,map_smul,smul_apply,smul_eq_mul,smul_eq_mul,kn];ring
    have fut:H.flightDirection (R b)<0:=by
      rw [atB];change H.g p (B • k) (H.timeDirection p)<0
      rw [map_smul,smul_apply,smul_eq_mul];exact mul_neg_of_pos_of_neg bp kf
    obtain ⟨g0,g1,cont,_,_,trueAt⟩:=H.every_finite_closed_piece_of_the_original_maximal_affine_ray_between_two_attained_parameters_is_a_true_physical_future_null_unit_segment_with_its_own_two_endpoint_velocities z a b lt aI bI en fut
    have start:γ 0=p:=g0.trans (congrArg Prod.fst atA)
    have finish:γ 1=p:=g1.trans (congrArg Prod.fst atB)
    let h:=fun t:ℝ=>A*((b-a)*t)
    have real:Tendsto h (𝓝 0) (𝓝 0):=by
      have con:Continuous h:=by dsimp [h];fun_prop
      simpa only [h,mul_zero] using con.tendsto 0
    have near:∀ᶠ t:ℝ in 𝓝 0,γ t∈H.HplusClosed:=by
      filter_upwards [real.eventually native,real (law.1.mem_nhds zi)] with t inH ht
      have rem: (h t)/A+a=(b-a)*t+a:=by dsimp [h];field_simp
      have e:= (H.restarting_the_original_maximal_geodesic_at_an_attained_positively_rescaled_physical_phase_keeps_its_exact_event_and_velocity_for_every_signed_time_of_the_restarted_geodesic z z a A ap aI atA (h t) ht).2
      rw [rem] at e
      have base:=congrArg (fun v:M×SpaceTimeModel=>v.1) e
      change γ t=(H.originalCenteredAffinePhase z (h t)).1 at base
      rw [base];exact inH
    have a₀:=trueAt 0 (show (0:ℝ)∈Icc (0:ℝ) 1 from ⟨le_rfl,zero_le_one⟩)
    have ends:=H.the_original_smooth_spacelike_section_at_its_true_ordinary_future_face_excludes_every_ambient_future_or_past_causal_return_of_its_initial_horizon_germ C ac γ (start.symm ▸ ordinary) K ρ (start.symm ▸ sm) (start.symm ▸ zero) (start.symm ▸ rep) (start.symm ▸ kernel) (start.symm ▸ sectionNear) a₀.1 cont near
      (fun t ht=>⟨(trueAt t (Ioo_subset_Icc_self ht)).1,(trueAt t (Ioo_subset_Icc_self ht)).2.2⟩) a₀.2.1 a₀.2.2.2
    exact ends (finish.symm ▸ inCl)
  intro t ht d d0 he
  rcases lt_trichotomy t 0 with lt|eq|gt
  · exact (noLoop t 0 d 1 lt ht zi d0 zero_lt_one he ze).elim
  · exact eq
  · exact (noLoop 0 t 1 d gt zi ht zero_lt_one d0 ze he).elim
end
end EMClassification
#print axioms EMClassification.ClassificationInput.the_actual_ordinary_future_zero_edge_has_no_nontrivial_projective_self_return_anywhere_on_its_true_signed_maximal_original_affine_geodesic
