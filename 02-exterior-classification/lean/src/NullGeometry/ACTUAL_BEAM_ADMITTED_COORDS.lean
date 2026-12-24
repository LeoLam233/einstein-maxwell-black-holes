import NULL_AREA_ACTUAL_GRAPH_RAY_READ
import NULL_AREA_ACTUAL_BEAM_BOX_HIT_COORDS
import TOD6_ACTUAL_BEAM_TIME_LOCAL_R3

open Set Filter Function
open scoped Topology Manifold
namespace EMClassification
noncomputable section

local instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2+1) :=
  ⟨finrank_euclideanSpace_fin⟩

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
attribute [local instance] actualPathCoverTopology

namespace ClassificationInput
variable (H : ClassificationInput (M:=M) (S:=S))

/-- Actual graph parametrization equals the unique in-box height
read of a genuine admitted beam, including endpoints at a finite
cut when the projection lies on the actual graph. -/
theorem actualBeamBox_admitted_graph_coords {x₀ : H.outside}
    {R : ℝ} {hR : H.R < R} {t : ℝ}
    (a : ActualEndUnitSphere) (p : M) (z₀ : SpaceTimeModel)
    (L : SpaceTimeModel ≃L[ℝ] SpaceTimeModel) {Y : Set SpaceModel}
    {d : ℝ} {b : Y → ℝ} (c : SpaceModel) (y : Y) (u : ℝ)
    (hu : u ∈ Ioo (-d) d)
    (hMap : z₀ + L (fluxBoxFrame 1 (by norm_num) (u,y.val)) ∈ (extChartAt STModel p).target)
    (had : let q := rayParameterFrame.symm c
      H.admittedRay x₀ hR t ((extChartAt LabelPlaneModel a).symm q.2) q.1)
    (hHit : let q := rayParameterFrame.symm c
      H.sphereRayEndpoint R t (q.1,(extChartAt LabelPlaneModel a).symm q.2) =
        (extChartAt STModel p).symm (z₀+L (fluxBoxFrame 1 (by norm_num) (u,y.val))))
    (hGraph : ∀ (x : Y) v, v ∈ Ioo (-d) d →
      ((extChartAt STModel p).symm (z₀+L (fluxBoxFrame 1 (by norm_num) (v,x.val))) ∈
        frontier (H.spherePast hR t) ↔ v = b x)) :
    let P := H.actualBeamBoxWrite R t a p z₀ L
    P c 0 = b y ∧ nullAreaGraphProjection (P c) = y.val := by
  let Φ := fun w : ℝ × SpaceModel => (extChartAt STModel p).symm
    (z₀+L (fluxBoxFrame 1 (by norm_num) w))
  let q := rayParameterFrame.symm c
  have hB := H.admittedRay_actual_graph_height (x₀:=x₀) (Φ:=Φ) (B:=b)
    hGraph (c:=(q.1,(extChartAt LabelPlaneModel a).symm q.2)) had hu hHit
  have hR := H.actualBeamBox_hit_coords R t a p z₀ L c u y.val hHit hMap
  exact ⟨hR.2.1.trans hB,hR.2.2⟩

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualBeamBox_admitted_graph_coords
