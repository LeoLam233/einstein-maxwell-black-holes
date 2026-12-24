import RAY_ACTUAL_OPEN_PARAMETERS_BOREL
import RAY_ACTUAL_ENDPOINT_GERM_R4

open Set Filter Function MeasureTheory
open scoped Topology Manifold
namespace EMClassification

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

attribute [local instance] actualPathCoverTopology
namespace ClassificationInput
noncomputable section

variable {H : ClassificationInput (M:=M) (S:=S)} {x₀ : H.outside}
    {R : ℝ} {hR : H.R < R} {time : ℝ}

theorem sphereRayEndpoint_continuousAt_admitted (hs : H.GoodSphere R)
    {b : ℝ × ActualEndUnitSphere} (hb : H.admittedRay x₀ hR time b.2 b.1) :
    ContinuousAt (H.sphereRayEndpoint R time) b := by
  obtain ⟨E,ht,ha,k,f,h⟩ := hb
  have hF := h.endpoint_continuous hs
  rw [ht,ha] at hF
  exact hF

theorem sphereRayEndpoint_continuousOn_open (hs : H.GoodSphere R) :
    ContinuousOn (H.sphereRayEndpoint R time) (H.openRayParameters x₀ hR time) :=
  fun _ hb => (sphereRayEndpoint_continuousAt_admitted hs
    (physicalRayCut_open_admitted hs hb.1 hb.2)).continuousWithinAt

variable [MeasurableSpace M] [BorelSpace M]

theorem sphereRayEndpoint_measurableOn_open (hs : H.GoodSphere R) :
    Measurable (fun b : H.openRayParameters x₀ hR time => H.sphereRayEndpoint R time b.val) := by
  have hC : Continuous (fun b : H.openRayParameters x₀ hR time => H.sphereRayEndpoint R time b.val) :=
    continuousOn_iff_continuous_domRestrict.mp (sphereRayEndpoint_continuousOn_open hs)
  exact hC.measurable

end
end ClassificationInput
end EMClassification

#print axioms EMClassification.ClassificationInput.sphereRayEndpoint_continuousAt_admitted
#print axioms EMClassification.ClassificationInput.sphereRayEndpoint_continuousOn_open
#print axioms EMClassification.ClassificationInput.sphereRayEndpoint_measurableOn_open
