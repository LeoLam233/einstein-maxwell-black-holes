import NULL_AREA_ACTUAL_GRAPH_CHART
import NULL_AREA_ACTUAL_PAST_EXHAUSTION
import NULL_AREA_ACTUAL_RAY_SHEET_IMAGE_R2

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
variable (H : ClassificationInput (M:=M) (S:=S)) {x₀ : H.outside} {R : ℝ} {hR : H.R < R} {t : ℝ}

/-- Read the true graph height at any genuinely admitted normal in
one physical chart. The condition need not distinguish an interior
and a finite terminal ray parameter. -/
theorem admittedRay_actual_graph_height
    {Φ : ℝ × SpaceModel → M} {d : ℝ} {Y : Set SpaceModel} {B : Y → ℝ}
    (hgraph : ∀ (x : Y) u, u ∈ Ioo (-d) d →
      (Φ (u,x.val) ∈ frontier (H.spherePast hR t) ↔ u = B x))
    {c : ℝ × ActualEndUnitSphere} (hc : H.admittedRay x₀ hR t c.2 c.1)
    {z : Y} {u : ℝ} (hu : u ∈ Ioo (-d) d)
    (he : H.sphereRayEndpoint R t c = Φ (u,z.val)) :
    u = B z := by
  apply (hgraph z u hu).1
  rw [← he]
  exact (admittedRay_endpoint_mem_raySheet hc).2

/-- Every point of the original ray sheet in the actual chart is hit
by precisely the allowed open or terminal ray family. -/
theorem actualRaySheet_graph_coverage (hs : H.GoodSphere R)
    {Φ : ℝ × SpaceModel → M} {d : ℝ} {Y : Set SpaceModel} {B : Y → ℝ}
    (hgraph : ∀ (x : Y) u, u ∈ Ioo (-d) d →
      (Φ (u,x.val) ∈ frontier (H.spherePast hR t) ↔ u = B x))
    (z : Y) (hZ : B z ∈ Ioo (-d) d) (hr : Φ (B z,z.val) ∈ H.rayRegion R) :
    ∃ c : ℝ × ActualEndUnitSphere, H.admittedRay x₀ hR t c.2 c.1 ∧
      H.sphereRayEndpoint R t c = Φ (B z,z.val) := by
  have hmem : Φ (B z,z.val) ∈ H.raySheet hR t :=
    ⟨hr,(hgraph z (B z) hZ).2 rfl⟩
  rw [← admittedRay_image_eq_raySheet (x₀:=x₀) hs] at hmem
  exact hmem

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.admittedRay_actual_graph_height
#print axioms EMClassification.ClassificationInput.actualRaySheet_graph_coverage
