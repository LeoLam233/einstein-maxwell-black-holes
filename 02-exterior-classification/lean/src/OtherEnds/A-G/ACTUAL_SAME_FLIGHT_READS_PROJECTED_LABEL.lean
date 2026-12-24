import TOD6_OTHER_END_ACTUAL_HIT_SPHERE_LABEL_SET_BOREL
import TOD6_OTHER_END_ACTUAL_ORIGINAL_CUT_SINGLE_HIT
open Set Filter Function MeasureTheory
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

/-- Once the local smooth hit is made with actual flights in the original
exterior, acausality identifies its parameter with any admitted hit. -/
theorem other_end_same_physical_local_flight_reads_sphere_hit_label
    (hs : H.GoodSphere R) (T : Set M) (hSub : T ⊆ range H.cut.inclusion)
    (a : ActualEndUnitSphere) (τ : ℝ) (p : M) (k : SpaceTimeModel)
    (hF : H.FlightIn H.outside τ (p,k) (H.sphereState time R a))
    (hp : p ∈ range H.cut.inclusion) :
    a ∈ H.otherEndActualHitSphereLabels x₀ hR time T ↔
      H.admittedRay x₀ hR time a τ ∧ H.sphereRayEndpoint R time (τ,a) ∈ T := by
  constructor
  · rintro ⟨s,hAdm,hsT⟩
    obtain ⟨E,htime,hlabel,l,f,h⟩ := hAdm
    have hf := h.flightIn
    change H.FlightIn H.outside s (H.coverPoint x₀ E.start,l)
      (H.coverPoint x₀ E.finish,E.endTangent) at hf
    rw [←E.end_state,htime,hlabel] at hf
    have hStart : H.sphereRayEndpoint R time (s,a) = H.coverPoint x₀ E.start :=
      congrArg Prod.fst (pastPhase_eq (a:=(s,H.sphereState time R a)) hf.forget)
    have he := hF.other_end_actual_flight_same_cut_duration hf hp
      (hStart ▸ hSub hsT) (hs.state_null a time) (hs.state_future a time).2
    exact he ▸ ⟨⟨E,htime,hlabel,l,f,h⟩,hsT⟩
  · rintro ⟨hAdm,hT⟩
    exact ⟨τ,hAdm,hT⟩

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_same_physical_local_flight_reads_sphere_hit_label