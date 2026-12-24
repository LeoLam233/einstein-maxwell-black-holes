import RAY_ACTUAL_OPEN_ENDPOINT_BOREL
import RAY_ACTUAL_INTERIOR

open Set Filter Function
open scoped Topology Manifold
namespace EMClassification
noncomputable section

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

attribute [local instance] actualPathCoverTopology
namespace ClassificationInput

variable {H : ClassificationInput (M:=M) (S:=S)} {x₀ : H.outside}
  {R : ℝ} {hR : H.R < R} {time : ℝ}

theorem admittedRay_endpoint_mem_raySheet {b : ℝ × ActualEndUnitSphere}
    (h : H.admittedRay x₀ hR time b.2 b.1) :
    H.sphereRayEndpoint R time b ∈ H.raySheet hR time := by
  obtain ⟨E,ht,ha,k,f,hshot⟩ := h
  have hf := hshot.flight
  rw [← E.end_state,ht,ha] at hf
  have he := congrArg Prod.fst (pastPhase_eq (a:=(b.1,H.sphereState time R b.2)) hf)
  have hfront := E.in_frontier Relation.ReflTransGen.refl hshot.reach
  have hU : H.coverPoint x₀ E.start ∈ H.rayRegion R := by
    refine ⟨(actualPathClassProjection x₀ E.start).property.2,?_⟩
    rintro ⟨u,hu,he⟩
    exact E.external ((Subtype.ext he : u = actualPathClassProjection x₀ E.start) ▸ hu)
  change (H.pastPhase (b.1,H.sphereState time R b.2)).1 ∈ _
  rw [he]
  exact ⟨hU,ht ▸ hfront⟩

theorem admittedRay_image_eq_raySheet (hs : H.GoodSphere R) :
    H.sphereRayEndpoint R time '' {b | H.admittedRay x₀ hR time b.2 b.1} = H.raySheet hR time := by
  ext p
  constructor
  · rintro ⟨b,hb,rfl⟩
    exact admittedRay_endpoint_mem_raySheet hb
  · intro hp
    obtain ⟨E,hpE,ht⟩ := H.actualSphereRay_exists x₀ hp
    obtain ⟨s,k,f,hshot⟩ := E.can_shoot hs
    have hf := hshot.flight
    rw [← E.end_state,ht] at hf
    have he := congrArg Prod.fst (pastPhase_eq (a:=(s,H.sphereState time R E.final)) hf)
    exact ⟨(s,E.final),⟨E,ht,rfl,k,f,hshot⟩,he.trans hpE⟩

/-- A genuine graph box makes the projected endpoint injective on its
open admitted ray pieces. Merely being in a regular inverse chart is
not used to infer that different branches have disjoint base images. -/
theorem actualSphereRay_projected_injective (hs : H.GoodSphere R)
    (Φ : ℝ × SpaceModel → M) (height : SpaceModel → ℝ)
    {A : Set (ℝ × ActualEndUnitSphere)} (hA : A ⊆ H.openRayParameters x₀ hR time)
    (p : (ℝ × ActualEndUnitSphere) → SpaceModel)
    (hread : ∀ b ∈ A, H.sphereRayEndpoint R time b = Φ (height (p b),p b)) :
    InjOn p A := by
  intro s hS t hT he
  apply sphereRayEndpoint_injOn_open hs (hA hS) (hA hT)
  rw [hread s hS,hread t hT,he]

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.admittedRay_endpoint_mem_raySheet
#print axioms EMClassification.ClassificationInput.admittedRay_image_eq_raySheet
#print axioms EMClassification.ClassificationInput.actualSphereRay_projected_injective
