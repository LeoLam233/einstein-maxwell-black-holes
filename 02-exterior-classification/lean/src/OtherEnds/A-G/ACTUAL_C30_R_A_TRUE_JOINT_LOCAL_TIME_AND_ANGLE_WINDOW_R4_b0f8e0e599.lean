import TOD6_OTHER_END_ACTUAL_C30R_EVERY_ORIGINAL_NULL_PHASE_OWNS_ONE_MAXIMAL_OPEN_INTERVAL_AND_ONE_ACTUAL_AFFINE_GEODESIC_GLUE_WITHOUT_ASSUMING_GEODESIC_COMPLETENESS_R3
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

theorem ClassificationInput.a_joint_original_geodesic_phase_on_a_screen_germ_owns_one_uniform_signed_window_of_its_actual_maximal_generator_at_every_one_of_those_labels
    (H:ClassificationInput (M:=M) (S:=S)) {Y:Type*} [NormedAddCommGroup Y]
    (c:Y→ℝ→M×SpaceTimeModel) (z:Y→M×SpaceTimeModel)
    (base:∀ᶠ y in 𝓝 (0:Y),c y 0=z y)
    (native:∀ᶠ u in 𝓝 (0:Y×ℝ),H.GeoAt (c u.1) u.2):
    ∃d>0,∀y:Y,‖y‖<d→∀t∈Ioo (-d) d,
      t∈H.originalCenteredAffineDomain (z y) ∧ H.originalCenteredAffinePhase (z y) t=c y t:=by
  obtain ⟨a,ap,za⟩:=Metric.mem_nhds_iff.mp base
  obtain ⟨b,bp,lb⟩:=Metric.mem_nhds_iff.mp native
  let d:=min a b
  have positive:0<d:=lt_min ap bp
  refine ⟨d,positive,?_⟩
  intro y hy
  have orig:c y 0=z y:=za (by rw [Metric.mem_ball,dist_zero_right];exact hy.trans_le (min_le_left _ _))
  have G(t:ℝ)(ht:t∈Ioo (-d) d):H.GeoAt (c y) t:=by
    apply @lb (y,t)
    rw [Metric.mem_ball,dist_zero_right,Prod.norm_def,Real.norm_eq_abs]
    exact max_lt (hy.trans_le (min_le_right _ _)) ((abs_lt.mpr ht).trans_le (min_le_right _ _))
  let P:H.OriginalAffineCenteredNativePatch (z y):=⟨-d,d,⟨by linarith,positive⟩,c y,orig,G⟩
  have eq:= (H.the_original_maximal_centered_affine_geodesic_is_one_real_physical_phase_on_its_open_signed_parameter_interval_and_restricts_to_every_finite_true_geodesic_patch_with_that_initial_event_and_velocity (z y)).2.2.2.1 P
  exact fun t ht=>⟨⟨P,ht⟩,eq ht⟩
end
end EMClassification
#print axioms EMClassification.ClassificationInput.a_joint_original_geodesic_phase_on_a_screen_germ_owns_one_uniform_signed_window_of_its_actual_maximal_generator_at_every_one_of_those_labels
