import TOD6_ACTUAL_STATIONARY_FLIGHT
import TOD6_OTHER_END_ACTUAL_C30R_THE_ORIGINAL_STATIONARY_ISOMETRY_COMMUTES_WITH_THE_WHOLE_TRUE_MAXIMAL_SIGNED_AFFINE_GEODESIC_AND_PRESERVES_ITS_OWN_DOMAIN_AND_PHYSICAL_VELOCITY_EXACTLY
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

namespace ClassificationInput
theorem the_true_stationary_action_on_original_physical_phases_composes_with_the_original_time_sum_and_commutes_with_rescaling_the_physical_velocity
    (H:ClassificationInput (M:=M) (S:=S)):
    (∀s t:ℝ,∀z:M×SpaceTimeModel,H.stationaryPhase t (H.stationaryPhase s z)=H.stationaryPhase (t+s) z) ∧
    (∀s d:ℝ,∀z:M×SpaceTimeModel,H.stationaryPhase s (phaseScale d z)=phaseScale d (H.stationaryPhase s z)) ∧
    ∀z:M×SpaceTimeModel,H.stationaryPhase 0 z=z:=by
  refine ⟨?_,?_,?_⟩
  · intro s t z
    obtain ⟨p,v⟩:=z
    have d₁:MDifferentiableAt STModel STModel (H.flow.eval s) p:=(H.metric_stationary s).1.contMDiffAt.mdifferentiableAt (by simp)
    have d₂:MDifferentiableAt STModel STModel (H.flow.eval t) (H.flow.eval s p):=(H.metric_stationary t).1.contMDiffAt.mdifferentiableAt (by simp)
    have comp:H.flow.eval t ∘ H.flow.eval s=H.flow.eval (t+s):=by
      funext q;exact (H.flow.add t s q).symm
    apply Prod.ext
    · exact (H.flow.add t s p).symm
    · have h:=mfderiv_comp_apply p d₂ d₁ v
      rw [comp] at h
      exact h.symm
  · intro s d z
    apply Prod.ext
    · rfl
    · exact (mfderiv STModel STModel (H.flow.eval s) z.1).map_smul d z.2
  · intro z
    exact Prod.ext (H.flow.zero z.1) (H.framePush_zero z.1 z.2)
end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.the_true_stationary_action_on_original_physical_phases_composes_with_the_original_time_sum_and_commutes_with_rescaling_the_physical_velocity
