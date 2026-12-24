import TOD6_OTHER_END_ACTUAL_FORWARD_LEVEL_ADMITTED_R2
import TOD6_OTHER_END_ACTUAL_SAME_FLIGHT_READS_PROJECTED_LABEL
open Set Filter Function
open scoped Topology Manifold
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
namespace ClassificationInput
variable {H : ClassificationInput (M:=M) (S:=S)} {x₀ : H.outside}
    {R : ℝ} {hR : H.R < R} {time : ℝ}

/-- Fixed physical hit on a given target. Only the value outside the admitted
label set is arbitrary. -/
def otherEndActualTargetHit (T : Set M) (a : ActualEndUnitSphere) : M := by
  classical
  exact if h : a ∈ H.otherEndActualHitSphereLabels x₀ hR time T then
    H.sphereRayEndpoint R time (Classical.choose h,a) else x₀.val

theorem other_end_same_label_target_hit_reads_the_admitted_parameter
    (hs : H.GoodSphere R) (T : Set M) (hSub : T ⊆ range H.cut.inclusion)
    (a : ActualEndUnitSphere) (s : ℝ)
    (hAdm : H.admittedRay x₀ hR time a s)
    (hT : H.sphereRayEndpoint R time (s,a) ∈ T) :
    otherEndActualTargetHit (H:=H) (x₀:=x₀) (hR:=hR) (time:=time) T a =
      H.sphereRayEndpoint R time (s,a) := by
  classical
  have ha : a ∈ H.otherEndActualHitSphereLabels x₀ hR time T := ⟨s,hAdm,hT⟩
  rw [otherEndActualTargetHit, dite_eq_left ha]
  have hsData := Classical.choose_spec ha
  obtain ⟨E,hEt,hEa,k,f,h⟩ := hAdm
  have hF := h.flightIn
  change H.FlightIn H.outside s (H.coverPoint x₀ E.start,k)
    (H.coverPoint x₀ E.finish,E.endTangent) at hF
  rw [←E.end_state,hEt,hEa] at hF
  have hStart : H.sphereRayEndpoint R time (s,a) = H.coverPoint x₀ E.start :=
    congrArg Prod.fst (pastPhase_eq (a:=(s,H.sphereState time R a)) hF.forget)
  obtain ⟨E',ht,hl,k',f',h'⟩ := hsData.1
  have hF' := h'.flightIn
  change H.FlightIn H.outside (Classical.choose ha) (H.coverPoint x₀ E'.start,k')
    (H.coverPoint x₀ E'.finish,E'.endTangent) at hF'
  rw [←E'.end_state,ht,hl] at hF'
  have hStart' : H.sphereRayEndpoint R time (Classical.choose ha,a) = H.coverPoint x₀ E'.start :=
    congrArg Prod.fst (pastPhase_eq (a:=(Classical.choose ha,H.sphereState time R a)) hF'.forget)
  have he := hF.other_end_actual_flight_same_cut_duration hF' (hStart ▸ hSub hT)
    (hStart' ▸ hSub hsData.2) (hs.state_null a time) (hs.state_future a time).2
  rw [he]

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_same_label_target_hit_reads_the_admitted_parameter

