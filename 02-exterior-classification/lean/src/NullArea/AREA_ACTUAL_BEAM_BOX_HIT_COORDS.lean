import NULL_AREA_ACTUAL_BEAM_BOX_WRITE_R2
import NULL_AREA_PROJECTED_BEAM_DET_R3
import NULL_AREA_ACTUAL_GRAPH_RAY_READ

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

theorem nullArea_fluxBoxFrame_one_coords (u : ℝ) (z : SpaceModel) :
    let v := fluxBoxFrame 1 (by norm_num) (u,z)
    v 0 = u ∧ nullAreaGraphProjection v = z := by
  dsimp only
  constructor
  · change 1*u=u
    exact one_mul _
  · ext i
    rfl

namespace ClassificationInput
variable (H : ClassificationInput (M:=M) (S:=S))

/-- The actual beam endpoint in an affine graph box has precisely
the written height and the written orthogonal base projection. -/
theorem actualBeamBox_hit_coords (R t : ℝ) (a : ActualEndUnitSphere)
    (p : M) (z₀ : SpaceTimeModel) (L : SpaceTimeModel ≃L[ℝ] SpaceTimeModel)
    (c : SpaceModel) (u : ℝ) (x : SpaceModel)
    (h : let q := fluxBoxFrame 1 (by norm_num) (u,x)
      let b := rayParameterFrame.symm c
      H.sphereRayEndpoint R t (b.1,(extChartAt LabelPlaneModel a).symm b.2) =
        (extChartAt STModel p).symm (z₀+L q))
    (hO : z₀+L (fluxBoxFrame 1 (by norm_num) (u,x)) ∈ (extChartAt STModel p).target) :
    let P := H.actualBeamBoxWrite R t a p z₀ L
    P c = fluxBoxFrame 1 (by norm_num) (u,x) ∧ P c 0 = u ∧ nullAreaGraphProjection (P c) = x := by
  let e := extChartAt STModel p
  let q := fluxBoxFrame 1 (by norm_num) (u,x)
  let b := rayParameterFrame.symm c
  let P := H.actualBeamBoxWrite R t a p z₀ L
  have he : P c = q := by
    change L.symm (e (H.sphereRayEndpoint R t (b.1,(extChartAt LabelPlaneModel a).symm b.2))-z₀) = q
    change H.sphereRayEndpoint R t (b.1,(extChartAt LabelPlaneModel a).symm b.2) =
      e.symm (z₀+L q) at h
    rw [h,e.right_inv hO]
    rw [show z₀+L q-z₀ = L q by abel,L.symm_apply_apply]
  refine ⟨he,?_⟩
  change P c 0 = u ∧ nullAreaGraphProjection (P c) = x
  rw [he]
  exact nullArea_fluxBoxFrame_one_coords u x

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.nullArea_fluxBoxFrame_one_coords
#print axioms EMClassification.ClassificationInput.actualBeamBox_hit_coords
