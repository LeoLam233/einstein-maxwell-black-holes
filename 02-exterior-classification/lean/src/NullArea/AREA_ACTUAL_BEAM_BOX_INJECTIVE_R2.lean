import RAY_ACTUAL_OPEN_PARAMETERS
import NULL_AREA_AFFINE_PARAMETER_FRAME_R3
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
namespace ClassificationInput
variable (H : ClassificationInput (M:=M) (S:=S))

/-- A physical open-ray portion whose endpoint lies on the true
one-height graph has injective base projection. An endpoint elsewhere
on a geodesic extension is not part of this assertion. -/
theorem actualOpenRay_graphProject_injOn {x₀ : H.outside} {R : ℝ} {hR : H.R < R}
    {t : ℝ} (hs : H.GoodSphere R) (a : ActualEndUnitSphere)
    (D : Set SpaceModel)
    (P : SpaceModel → SpaceModel) (u : SpaceModel → ℝ)
    (Φ : ℝ × SpaceModel → M) (B : SpaceModel → ℝ)
    (hlabel : ∀ c ∈ D, (rayParameterFrame.symm c).2 ∈ (extChartAt LabelPlaneModel a).target)
    (hopen : ∀ c ∈ D, let b := rayParameterFrame.symm c
      (b.1,(extChartAt LabelPlaneModel a).symm b.2) ∈ H.openRayParameters x₀ hR t)
    (hgraph : ∀ c ∈ D, u c = B (P c))
    (hread : ∀ c ∈ D, let b := rayParameterFrame.symm c
      H.sphereRayEndpoint R t (b.1,(extChartAt LabelPlaneModel a).symm b.2) =
        Φ (u c,P c)) : InjOn P D := by
  intro c hc d hd heq
  let e := extChartAt LabelPlaneModel a
  let J : SpaceModel → ℝ × ActualEndUnitSphere := fun c =>
    ((rayParameterFrame.symm c).1,e.symm (rayParameterFrame.symm c).2)
  have heu : u c = u d := (hgraph c hc).trans ((congrArg B heq).trans (hgraph d hd).symm)
  have hE : H.sphereRayEndpoint R t (J c) = H.sphereRayEndpoint R t (J d) := by
    rw [show H.sphereRayEndpoint R t (J c) = Φ (u c,P c) from hread c hc,
      show H.sphereRayEndpoint R t (J d) = Φ (u d,P d) from hread d hd,heu,heq]
  have h := (sphereRayEndpoint_injOn_open hs) (hopen c hc) (hopen d hd) hE
  apply rayParameterFrame.symm.injective
  refine Prod.ext (congrArg (fun b : ℝ × ActualEndUnitSphere => b.1) h) ?_
  have hL := congrArg (fun b : ℝ × ActualEndUnitSphere => e b.2) h
  change e (e.symm (rayParameterFrame.symm c).2) =
    e (e.symm (rayParameterFrame.symm d).2) at hL
  rwa [e.right_inv (hlabel c hc),e.right_inv (hlabel d hd)] at hL

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualOpenRay_graphProject_injOn
