import NULL_AREA_ACTUAL_GRAPH_RAY_READ
import RAY_ACTUAL_OPEN_PARAMETERS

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
variable (H : ClassificationInput (M:=M) (S:=S))

/-- Distinct original sphere-label pieces do not duplicate any
regular graph flux. This uses the actual open-ray injection before
making any choice of stereographic chart. -/
theorem actualOpenRay_graphLabelImages_pairwise_disjoint
    {ι : Type*} {x₀ : H.outside} {R : ℝ} {hR : H.R < R} {t : ℝ}
    (hs : H.GoodSphere R) (C : ι → Set ActualEndUnitSphere)
    (D : ι → Set (ℝ × ActualEndUnitSphere))
    (hsep : Pairwise (Disjoint on C)) (hC : ∀ i x, x ∈ D i → x.2 ∈ C i)
    (hD : ∀ i, D i ⊆ H.openRayParameters x₀ hR t)
    (P : ℝ × ActualEndUnitSphere → SpaceModel)
    (b : SpaceModel → ℝ) (Φ : ℝ × SpaceModel → M)
    (hread : ∀ i x, x ∈ D i →
      H.sphereRayEndpoint R t x = Φ (b (P x),P x)) :
    Pairwise (Disjoint on fun i => P '' D i) := by
  intro i j hij
  apply disjoint_left.mpr
  rintro z ⟨x,hx,hxz⟩ ⟨y,hy,hyz⟩
  have hEq : P x = P y := hxz.trans hyz.symm
  have hEnds : H.sphereRayEndpoint R t x = H.sphereRayEndpoint R t y := by
    rw [hread i x hx,hread j y hy,hEq]
  have hxy : x = y := (sphereRayEndpoint_injOn_open hs) (hD i hx) (hD j hy) hEnds
  have hxC : x.2 ∈ C i := hC i x hx
  have hyC : x.2 ∈ C j := hxy.symm ▸ hC j y hy
  exact disjoint_left.mp (hsep hij) hxC hyC

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualOpenRay_graphLabelImages_pairwise_disjoint
