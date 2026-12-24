import TOD6_ACTUAL_BEAM_TIME_LOCAL_R3
import NULL_AREA_ACTUAL_TEST_WRITE_R2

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

/-- Away from the topological support of the original scalar test,
the real derivative along an admitted null ray vanishes. This is
the premise that allows removal of the partition on the resulting
ray integrand, not an unsupported global partition-of-unity. -/
theorem actualRayTest_deriv_zero_off_support {x₀ : H.outside} {R : ℝ} {hR : H.R < R}
    {t s : ℝ} (hs : H.GoodSphere R) (a : ActualEndUnitSphere)
    {z : LabelPlane} (hz : z ∈ (extChartAt LabelPlaneModel a).target)
    (had : H.admittedRay x₀ hR t ((extChartAt LabelPlaneModel a).symm z) s)
    (φ : M → ℝ)
    (h : H.sphereRayEndpoint R t (s,(extChartAt LabelPlaneModel a).symm z) ∉ tsupport φ) :
    deriv (fun u : ℝ => φ (H.sphereRayEndpoint R t
      (u,(extChartAt LabelPlaneModel a).symm z))) s = 0 := by
  let X := fun u : ℝ => H.sphereRayEndpoint R t (u,(extChartAt LabelPlaneModel a).symm z)
  have hC : ContinuousAt X s := H.actualBeam_endpoint_continuous_time hs a hz had
  have hzero : φ =ᶠ[𝓝 (X s)] (0 : M → ℝ) := notMem_tsupport_iff_eventuallyEq.mp h
  have h' : (φ ∘ X) =ᶠ[𝓝 s] (0 : ℝ → ℝ) := hC.eventually hzero
  exact ((hasDerivAt_const s (0:ℝ)).congr_of_eventuallyEq h').deriv

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualRayTest_deriv_zero_off_support
