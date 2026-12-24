import RAY_ACTUAL_PAST_DOMAIN_R2
import RAY_ACTUAL_SHOT_FLIGHT_R2

open Set Filter Function
open scoped Topology Manifold
namespace EMClassification

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

attribute [local instance] actualPathCoverTopology
namespace ClassificationInput
noncomputable section

variable (H : ClassificationInput (M:=M) (S:=S)) {R : ℝ}

def sphereRayEndpoint (R t : ℝ) (b : ℝ × ActualEndUnitSphere) : M :=
  (H.pastPhase (b.1,H.sphereState t R b.2)).1

/-- The actual ray map covers the original N_t using normal rays from
the actual translated large sphere. No global choice of chart labels,
generator endpoints, or geodesic completeness is assumed. -/
theorem raySheet_pastPhase_covers (x0 : H.outside) (hR : H.R < R)
    (hs : H.GoodSphere R) {t : ℝ} {p : M} (hp : p ∈ H.raySheet hR t) :
    ∃ b : ℝ × ActualEndUnitSphere, 0 < b.1 ∧
      (b.1,H.sphereState t R b.2) ∈ H.pastFlightDomain ∧ H.sphereRayEndpoint R t b = p := by
  obtain ⟨E,hE,ht⟩ := H.actualSphereRay_exists x0 hp
  obtain ⟨s,k,f,h⟩ := E.can_shoot hs
  have hflight := h.flight
  rw [← E.end_state,ht] at hflight
  refine ⟨(s,E.final),h.pos,⟨_,hflight⟩,?_⟩
  have he := pastPhase_eq (a:=(s,H.sphereState t R E.final)) hflight
  exact (congrArg Prod.fst he).trans hE

end
end ClassificationInput
end EMClassification

#print axioms EMClassification.ClassificationInput.raySheet_pastPhase_covers
