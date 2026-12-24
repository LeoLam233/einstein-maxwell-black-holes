import NULL_AREA_ACTUAL_BEAM_BOX_WRITE_R2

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

namespace ClassificationInput
variable (H : ClassificationInput (M:=M) (S:=S))

/-- The actual beam derivative in any physical affine graph box is
the chain rule applied to a local geodesic witness in an original
chart. This compares jet data without choosing another ray. -/
theorem actualBeamBoxWrite_fderiv_of_chart {R t : ℝ}
    (a : ActualEndUnitSphere) (p q : M) (z₀ : SpaceTimeModel)
    (L : SpaceTimeModel ≃L[ℝ] SpaceTimeModel) {b : ℝ × LabelPlane}
    {P : ℝ × LabelPlane → SpaceTimeModel} (hP : DifferentiableAt ℝ P b)
    (hg : ∀ᶠ d in 𝓝 b, P d ∈ (extChartAt STModel p).target ∧
      H.sphereRayEndpoint R t (d.1,(extChartAt LabelPlaneModel a).symm d.2) =
        (extChartAt STModel p).symm (P d))
    (hq : H.sphereRayEndpoint R t (b.1,(extChartAt LabelPlaneModel a).symm b.2) ∈
      (extChartAt STModel q).source)
    (u : SpaceModel) :
    fderiv ℝ (H.actualBeamBoxWrite R t a q z₀ L) (rayParameterFrame b) u =
      L.symm (fderiv ℝ (H.rechart p q) (P b) (fderiv ℝ P b (rayParameterFrame.symm u))) := by
  let e := extChartAt STModel p
  let y := H.sphereRayEndpoint R t (b.1,(extChartAt LabelPlaneModel a).symm b.2)
  have hz : P b ∈ e.target := hg.self_of_nhds.1
  have hy : y = e.symm (P b) := hg.self_of_nhds.2
  have hp : y ∈ e.source := hy.symm ▸ e.map_target hz
  have hco : e y = P b := by rw [hy,e.right_inv hz]
  have hR : DifferentiableAt ℝ (H.rechart p q) (P b) := by
    rw [← hco]
    exact (H.rechart_iso hp hq).smooth.differentiableAt (by decide)
  let c := rayParameterFrame b
  have hb : rayParameterFrame.symm c = b := rayParameterFrame.symm_apply_apply b
  have hP' : HasFDerivAt P (fderiv ℝ P b) (rayParameterFrame.symm c) := hb.symm ▸ hP.hasFDerivAt
  have hR' : HasFDerivAt (H.rechart p q) (fderiv ℝ (H.rechart p q) (P b))
      (P (rayParameterFrame.symm c)) := by rw [hb]; exact hR.hasFDerivAt
  have hPR := hR'.comp c (hP'.comp c rayParameterFrame.symm.toContinuousLinearMap.hasFDerivAt)
  have hd := L.symm.toContinuousLinearMap.hasFDerivAt.comp c (hPR.sub_const z₀)
  have hge : ∀ᶠ d in 𝓝 c, P (rayParameterFrame.symm d) ∈ e.target ∧
      H.sphereRayEndpoint R t ((rayParameterFrame.symm d).1,
        (extChartAt LabelPlaneModel a).symm (rayParameterFrame.symm d).2) =
          e.symm (P (rayParameterFrame.symm d)) := by
    have hcont : ContinuousAt rayParameterFrame.symm c := rayParameterFrame.symm.continuous.continuousAt
    rw [← hb] at hg
    exact hcont.eventually hg
  have hd' := hd.congr_of_eventuallyEq (f₁:=H.actualBeamBoxWrite R t a q z₀ L) (by
    filter_upwards [hge] with d hD
    change L.symm (extChartAt STModel q
      (H.sphereRayEndpoint R t ((rayParameterFrame.symm d).1,
        (extChartAt LabelPlaneModel a).symm (rayParameterFrame.symm d).2)) - z₀) =
      L.symm (H.rechart p q (P (rayParameterFrame.symm d))-z₀)
    rw [hD.2,← e.right_inv hD.1,H.rechart_val (e.map_target hD.1) q,e.right_inv hD.1])
  change fderiv ℝ (H.actualBeamBoxWrite R t a q z₀ L) c u = _
  rw [hd'.fderiv]
  rfl

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualBeamBoxWrite_fderiv_of_chart
