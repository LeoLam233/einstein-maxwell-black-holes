import NULL_AREA_TRUE_ENDPOINT_RECHART_R2
import NULL_AREA_AFFINE_PARAMETER_FRAME_R3
import NULL_AREA_ACTUAL_BOX_METRIC

open Set Filter Function
open scoped Topology Manifold ContDiff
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

/-- The actual ray endpoint in affine spacetime-box coordinates and
in the unit-volume affine-time and two sphere-label parameters. -/
def actualBeamBoxWrite (R t : ℝ) (a : ActualEndUnitSphere) (q : M)
    (z₀ : SpaceTimeModel) (L : SpaceTimeModel ≃L[ℝ] SpaceTimeModel) (c : SpaceModel) : SpaceTimeModel :=
  let b := rayParameterFrame.symm c
  L.symm (extChartAt STModel q
    (H.sphereRayEndpoint R t (b.1,(extChartAt LabelPlaneModel a).symm b.2)) - z₀)

/-- This is a single real endpoint function with C² at each admitted
point, including cuts; the existence of local extensions does not
require reselecting a beam on each branch. -/
theorem actualBeamBoxWrite_smooth {x₀ : H.outside}
    {R : ℝ} {hR : H.R < R} {t : ℝ} (hs : H.GoodSphere R)
    (a : ActualEndUnitSphere) (q : M) (z₀ : SpaceTimeModel)
    (L : SpaceTimeModel ≃L[ℝ] SpaceTimeModel) {c : SpaceModel}
    (hb : (rayParameterFrame.symm c).2 ∈ (extChartAt LabelPlaneModel a).target)
    (had : H.admittedRay x₀ hR t
      ((extChartAt LabelPlaneModel a).symm (rayParameterFrame.symm c).2) (rayParameterFrame.symm c).1)
    (hq : H.sphereRayEndpoint R t
      ((rayParameterFrame.symm c).1,(extChartAt LabelPlaneModel a).symm (rayParameterFrame.symm c).2) ∈
        (extChartAt STModel q).source) :
    ContDiffAt ℝ (1+1) (H.actualBeamBoxWrite R t a q z₀ L) c := by
  obtain ⟨P,hP,he⟩ := sphereRayEndpoint_label_germ_in_chart hs a q hb had hq
  let D : SpaceModel → SpaceTimeModel := fun x => L.symm (P (rayParameterFrame.symm x)-z₀)
  have hD : ContDiffAt ℝ (1+1) D c :=
    L.symm.contDiff.contDiffAt.comp c
      ((hP.comp c rayParameterFrame.symm.contDiff.contDiffAt).sub contDiffAt_const)
  apply hD.congr_of_eventuallyEq
  have hmap := rayParameterFrame.symm.continuous.continuousAt.eventually he
  filter_upwards [hmap] with x hx
  exact congrArg (fun y : SpaceTimeModel => L.symm (y-z₀)) hx.2.symm

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualBeamBoxWrite_smooth
