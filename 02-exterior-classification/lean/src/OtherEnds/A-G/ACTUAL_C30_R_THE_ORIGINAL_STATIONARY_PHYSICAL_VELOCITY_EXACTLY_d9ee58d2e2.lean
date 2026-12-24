import TOD6_ACTUAL_STATIONARY_FLIGHT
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

open ClassificationInput

theorem ClassificationInput.the_actual_stationary_isometry_commutes_at_every_attained_signed_affine_parameter_with_the_original_maximal_geodesic_and_preserves_its_entire_native_parameter_domain
    (H:ClassificationInput (M:=M) (S:=S))(s:ℝ)(z:M×SpaceTimeModel):
    H.originalCenteredAffineDomain (H.stationaryPhase s z)=H.originalCenteredAffineDomain z ∧
      ∀t∈H.originalCenteredAffineDomain z,H.originalCenteredAffinePhase (H.stationaryPhase s z) t=H.stationaryPhase s (H.originalCenteredAffinePhase z t):=by
  have fwd(a:ℝ)(v:M×SpaceTimeModel)(t:ℝ)(ht:t∈H.originalCenteredAffineDomain v):
      t∈H.originalCenteredAffineDomain (H.stationaryPhase a v) ∧
      H.originalCenteredAffinePhase (H.stationaryPhase a v) t=H.stationaryPhase a (H.originalCenteredAffinePhase v t):=by
    obtain ⟨P,h⟩:=ht
    let Q:H.OriginalAffineCenteredNativePatch (H.stationaryPhase a v):=
      ⟨P.lo,P.hi,P.zero,H.stationaryPhase a ∘ P.path,congrArg (H.stationaryPhase a) P.start,fun u hu=>H.stationaryPhase_geoAt a (P.geo u hu)⟩
    have old:=(H.the_original_maximal_centered_affine_geodesic_is_one_real_physical_phase_on_its_open_signed_parameter_interval_and_restricts_to_every_finite_true_geodesic_patch_with_that_initial_event_and_velocity v).2.2.2.1 P h
    have new:=(H.the_original_maximal_centered_affine_geodesic_is_one_real_physical_phase_on_its_open_signed_parameter_interval_and_restricts_to_every_finite_true_geodesic_patch_with_that_initial_event_and_velocity (H.stationaryPhase a v)).2.2.2.1 Q (show t∈Ioo Q.lo Q.hi from h)
    exact ⟨⟨Q,h⟩,new.trans (congrArg (H.stationaryPhase a) old.symm)⟩
  have inv:H.stationaryPhase (-s) (H.stationaryPhase s z)=z:=by
    obtain ⟨p,w⟩:=z
    have fore:MDifferentiableAt STModel STModel (H.flow.eval s) p:=(H.metric_stationary s).1.contMDiffAt.mdifferentiableAt (by simp)
    have back:MDifferentiableAt STModel STModel (H.flow.eval (-s)) (H.flow.eval s p):=(H.metric_stationary (-s)).1.contMDiffAt.mdifferentiableAt (by simp)
    have eq:H.flow.eval (-s) ∘ H.flow.eval s=H.flow.eval 0:=by funext x;change H.flow.eval (-s) (H.flow.eval s x)=H.flow.eval 0 x;rw [←H.flow.add,neg_add_cancel]
    have d:=mfderiv_comp_apply p back fore w
    rw [eq] at d
    have vec:H.framePush (-s) (H.flow.eval s p) (H.framePush s p w)=w:=d.symm.trans (H.framePush_zero p w)
    apply Prod.ext
    · change H.flow.eval (-s) (H.flow.eval s p)=p;rw [←H.flow.add,neg_add_cancel,H.flow.zero]
    · exact vec
  refine ⟨Set.Subset.antisymm (fun t ht=>?_) (fun t ht=>(fwd s z t ht).1),fun t ht=>(fwd s z t ht).2⟩
  simpa only [inv] using (fwd (-s) (H.stationaryPhase s z) t ht).1
end
end EMClassification
#print axioms EMClassification.ClassificationInput.the_actual_stationary_isometry_commutes_at_every_attained_signed_affine_parameter_with_the_original_maximal_geodesic_and_preserves_its_entire_native_parameter_domain
