import NULL_AREA_TRUE_LABEL_ENDPOINT_R2
import NULL_AREA_ACTUAL_VOLUME_RECHART_R5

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

variable {H : ClassificationInput (M:=M) (S:=S)} {x₀ : H.outside}
  {R : ℝ} {hR : H.R < R} {time : ℝ}

/-- The true local ray map may be written in any prescribed physical
graph chart meeting the ray endpoint, with the same affine parameter
and label coordinates. This includes a finite terminal endpoint. -/
theorem sphereRayEndpoint_label_germ_in_chart (hs : H.GoodSphere R)
    (a : ActualEndUnitSphere) {b : ℝ × LabelPlane} (q : M)
    (hb : b.2 ∈ (extChartAt LabelPlaneModel a).target)
    (had : H.admittedRay x₀ hR time ((extChartAt LabelPlaneModel a).symm b.2) b.1)
    (hq : H.sphereRayEndpoint R time (b.1,(extChartAt LabelPlaneModel a).symm b.2) ∈
      (extChartAt STModel q).source) :
    ∃ P : ℝ × LabelPlane → SpaceTimeModel, ContDiffAt ℝ (1+1) P b ∧
      ∀ᶠ c in 𝓝 b, P c ∈ (extChartAt STModel q).target ∧
        P c = extChartAt STModel q
          (H.sphereRayEndpoint R time (c.1,(extChartAt LabelPlaneModel a).symm c.2)) := by
  obtain ⟨p,P,hP,hg⟩ := sphereRayEndpoint_label_germ hs a hb had
  let y := H.sphereRayEndpoint R time (b.1,(extChartAt LabelPlaneModel a).symm b.2)
  let e := extChartAt STModel p
  have hz : P b ∈ e.target := hg.self_of_nhds.1
  have hy : y = e.symm (P b) := hg.self_of_nhds.2
  have hyP : y ∈ e.source := hy.symm ▸ e.map_target hz
  have he : e y = P b := by rw [hy,e.right_inv hz]
  have hR : ContDiffAt ℝ (1+1) (H.rechart p q) (P b) := by
    rw [← he]
    exact (H.rechart_iso hyP hq).smooth
  have hyC : ContinuousAt (e.symm ∘ P) b :=
    ((continuousOn_extChartAt_symm p).continuousAt
      ((isOpen_extChartAt_target p).mem_nhds hz)).comp hP.continuousAt
  have hq' : (e.symm ∘ P) b ∈ (extChartAt STModel q).source := by
    change e.symm (P b) ∈ _
    rw [← hy]
    exact hq
  have hnear : ∀ᶠ c in 𝓝 b, e.symm (P c) ∈ (extChartAt STModel q).source :=
    hyC.eventually ((isOpen_extChartAt_source q).eventually_mem hq')
  refine ⟨H.rechart p q ∘ P,hR.comp b hP,?_⟩
  filter_upwards [hg,hnear] with c hc hQc
  have hEq : (H.rechart p q ∘ P) c = extChartAt STModel q (e.symm (P c)) := by
    change H.rechart p q (P c) = _
    rw [← e.right_inv hc.1,H.rechart_val (e.map_target hc.1) q,e.right_inv hc.1]
  rw [hEq,hc.2]
  exact ⟨(extChartAt STModel q).map_source hQc,rfl⟩

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.sphereRayEndpoint_label_germ_in_chart
