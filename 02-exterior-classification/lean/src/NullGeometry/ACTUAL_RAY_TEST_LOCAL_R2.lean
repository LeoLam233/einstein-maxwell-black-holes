import NULL_AREA_TRUE_LABEL_ENDPOINT_R2
import NULL_AREA_ACTUAL_TEST_WRITE_R2
import RAY_ACTUAL_BEAM_AT_ZERO_R2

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

theorem actualRayTest_positive_smooth {x₀ : H.outside} {R : ℝ} {hR : H.R < R}
    {t s : ℝ} (hs : H.GoodSphere R) (a : ActualEndUnitSphere)
    {z : LabelPlane} (hz : z ∈ (extChartAt LabelPlaneModel a).target)
    (had : H.admittedRay x₀ hR t ((extChartAt LabelPlaneModel a).symm z) s)
    {φ : M → ℝ} (hφ : ContMDiff STModel 𝓘(ℝ) ∞ φ) :
    ContDiffAt ℝ 1 (fun u => φ (H.sphereRayEndpoint R t
      (u,(extChartAt LabelPlaneModel a).symm z))) s := by
  obtain ⟨p,F,hF,hEq⟩ := sphereRayEndpoint_label_germ (b:=(s,z)) hs a hz had
  let e := extChartAt STModel p
  let c : ℝ → ℝ × LabelPlane := fun u => (u,z)
  have hc : ContDiffAt ℝ 1 c s := contDiffAt_id.prodMk contDiffAt_const
  have hF₁ : ContDiffAt ℝ 1 F (c s) := hF.of_le (show (1:WithTop ℕ∞) ≤ 1+1 by decide)
  have hf : ContDiffAt ℝ 1 (φ ∘ e.symm) (F (c s)) :=
    (nullArea_actualTestWrite_smooth hφ p hEq.self_of_nhds.1).of_le (by decide)
  have hComp := hf.comp s (hF₁.comp s hc)
  apply hComp.congr_of_eventuallyEq
  filter_upwards [hc.continuousAt.eventually hEq] with u hu
  exact congrArg φ hu.2

/-- Initial-time test trace has a right-continuous smooth germ
from the original zero-time position beam, not a fictitious
extra admitted parameter at zero. -/
theorem ActualSphereRay.actualRayTest_zero_germ {x₀ : H.outside} {R : ℝ}
    {hR : H.R < R} (E : H.ActualSphereRay x₀ hR) (hs : H.GoodSphere R)
    {φ : M → ℝ} (hφ : ContMDiff STModel 𝓘(ℝ) ∞ φ) :
    ∃ F : ℝ → ℝ, ContDiffAt ℝ 1 F 0 ∧
      (fun u => φ (H.sphereRayEndpoint R E.time (u,E.final))) =ᶠ[𝓝[Ici 0] 0] F := by
  obtain ⟨p,F,hF⟩ := E.zero_position_beam hs
  let e := extChartAt STModel p
  let c : ℝ → ℝ × SpaceModel := fun u => (u,E.final.val)
  let U : ℝ × SpaceModel → SpaceTimeModel := fun b => (F b).1
  have hc : ContDiffAt ℝ 1 c 0 := contDiffAt_id.prodMk contDiffAt_const
  have hU : ContDiffAt ℝ 1 U (c 0) :=
    hF.smooth.fst.of_le (show (1:WithTop ℕ∞) ≤ 1+1 by decide)
  have hp := (hF.flight.self_of_nhds le_rfl E.final.property).1
  have hg : ContDiffAt ℝ 1 (φ ∘ e.symm) (U (c 0)) :=
    (nullArea_actualTestWrite_smooth hφ p hp).of_le (by decide)
  have hComp := hg.comp 0 (hU.comp 0 hc)
  refine ⟨_,hComp,?_⟩
  filter_upwards [nhdsWithin_le_nhds (hc.continuousAt.eventually hF.flight),
    self_mem_nhdsWithin] with u hu hu₀
  obtain ⟨_,v,hv⟩ := hu hu₀ E.final.property
  exact congrArg φ (congrArg Prod.fst
    (pastPhase_eq (a:=(u,H.sphereState E.time R E.final)) hv))

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualRayTest_positive_smooth
#print axioms EMClassification.ClassificationInput.ActualSphereRay.actualRayTest_zero_germ
