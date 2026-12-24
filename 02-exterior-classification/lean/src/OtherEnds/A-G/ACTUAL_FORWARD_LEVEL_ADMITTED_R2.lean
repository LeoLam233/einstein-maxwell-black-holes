import TOD6_OTHER_END_ACTUAL_FORWARD_LEVEL_ORIGINAL_RAY_R2
import RAY_ACTUAL_OPEN_ENDPOINT_BOREL
open Set Filter Function Metric
open scoped Topology Manifold
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

theorem ClassificationInput.other_end_forward_arrival_level_hits_original_admitted_endpoint
    (H : ClassificationInput (M:=M) (S:=S)) (x₀ : H.outside)
    (x : SpaceModel) (hx : H.R < ‖x‖) {R : ℝ} (hR : H.R < R) (hS : H.GoodSphere R)
    (a₀ : ActualEndUnitSphere) (p : H.outside) (t : ℝ)
    (hRegion : p.val ∈ H.rayRegion R)
    (ht : H.otherEndActualForwardArrival (range (H.actualSphereChart hR)) p = t) :
    ∃ b : ℝ × ActualEndUnitSphere, H.admittedRay x₀ hR t b.2 b.1 ∧
      H.sphereRayEndpoint R t b = p.val := by
  obtain ⟨E,hE,hEt⟩ := H.other_end_forward_arrival_level_gives_original_sphere_ray
    x₀ x hx hR a₀ p t hRegion ht
  obtain ⟨s,k,f,h⟩ := E.can_shoot hS
  refine ⟨(s,E.final),⟨E,hEt,rfl,k,f,h⟩,?_⟩
  rw [←hEt]
  have hfl := h.flight
  rw [←E.end_state] at hfl
  exact (congrArg Prod.fst (pastPhase_eq (a:=(s,H.sphereState E.time R E.final)) hfl)).trans hE

end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_forward_arrival_level_hits_original_admitted_endpoint