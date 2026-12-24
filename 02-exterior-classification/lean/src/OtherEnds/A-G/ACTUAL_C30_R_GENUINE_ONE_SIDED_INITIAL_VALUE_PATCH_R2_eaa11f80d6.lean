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

open ClassificationInput
attribute [local instance] actualPathCoverTopology

theorem ClassificationInput.the_whole_outgoing_half_of_a_true_one_sided_affine_geodesic_agrees_with_the_maximal_original_phase_by_gluing_the_genuine_negative_metric_initial_value_solution
    (H:ClassificationInput (M:=M) (S:=S))(z:M×SpaceTimeModel)(r:ℝ)(pos:0<r)
    (c:ℝ→M×SpaceTimeModel)(init:c 0=z)(geo:∀t∈Ico 0 r,H.GeoAt c t):
    ∀t∈Ico 0 r,t∈H.originalCenteredAffineDomain z ∧ H.originalCenteredAffinePhase z t=c t:=by
  obtain ⟨δ,dpos,band⟩:=H.the_true_maximal_affine_parameter_interval_from_every_original_spacetime_event_and_tangent_contains_a_genuine_two_sided_initial_interval_from_the_actual_metric_equation_without_an_affine_completeness_hypothesis z.1 z.2
  have i:(0:ℝ)∈H.originalCenteredAffineDomain z:=band ⟨neg_lt_zero.mpr dpos,dpos⟩
  obtain ⟨Q,_⟩:=i
  let f:ℝ→M×SpaceTimeModel:=fun s=>if s≤0 then Q.path s else c s
  have z₀:f 0=z:=by simpa only [f,ite_true,le_refl] using Q.start
  have realgeo(t:ℝ)(ht:t∈Ioo Q.lo r):H.GeoAt f t:=by
    rcases lt_trichotomy t 0 with left|same|right
    · apply (Q.geo t ⟨ht.1,left.trans Q.zero.2⟩).congr
      filter_upwards [Iio_mem_nhds left] with s hs
      exact ite_eq_left hs.le
    · subst t
      exact (Q.geo 0 Q.zero).join (geo 0 ⟨le_rfl,pos⟩) (Q.start.trans init.symm)
    · apply (geo t ⟨right.le,ht.2⟩).congr
      filter_upwards [Ioi_mem_nhds right] with s hs
      exact ite_eq_right (not_le_of_gt hs)
  let P:H.OriginalAffineCenteredNativePatch z:=⟨Q.lo,r,⟨Q.zero.1,pos⟩,f,z₀,realgeo⟩
  have atPatch:= (H.the_original_maximal_centered_affine_geodesic_is_one_real_physical_phase_on_its_open_signed_parameter_interval_and_restricts_to_every_finite_true_geodesic_patch_with_that_initial_event_and_velocity z).2.2.2.1 P
  intro t ht
  have loc:t∈Ioo P.lo P.hi:=⟨Q.zero.1.trans_le ht.1,ht.2⟩
  refine ⟨⟨P,loc⟩,(atPatch loc).trans ?_⟩
  rcases eq_or_lt_of_le ht.1 with same|strict
  · subst t;exact z₀.trans init.symm
  · exact ite_eq_right (not_le_of_gt strict)
end
end EMClassification
#print axioms EMClassification.ClassificationInput.the_whole_outgoing_half_of_a_true_one_sided_affine_geodesic_agrees_with_the_maximal_original_phase_by_gluing_the_genuine_negative_metric_initial_value_solution
