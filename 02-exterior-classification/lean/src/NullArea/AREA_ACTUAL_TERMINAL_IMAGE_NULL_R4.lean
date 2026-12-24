import NULL_AREA_ACTUAL_TERMINAL_PARAMETERS_NULL_R4
import NULL_AREA_NULL_SUBSET_PROJECTED_R3
import NULL_AREA_ACTUAL_BEAM_BOX_WRITE_R2
import NULL_AREA_PROJECTED_BEAM_DET_R3

open Set Filter Function MeasureTheory
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section

local instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2+1) :=
  ⟨finrank_euclideanSpace_fin⟩

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
  [MeasurableSpace M] [BorelSpace M]

attribute [local instance] actualPathCoverTopology
namespace ClassificationInput
variable (H : ClassificationInput (M:=M) (S:=S))

/-- Finite terminal points of the actual ray map project to a
Lebesgue-null set in any genuine affine graph box. Their values
at cut in the subsequent one-ray integration by parts are retained. -/
theorem actualBeamBox_terminal_image_null {x₀ : H.outside}
    {R : ℝ} {hR : H.R < R} {t : ℝ} (hs : H.GoodSphere R)
    (a : ActualEndUnitSphere) (p : M) (z₀ : SpaceTimeModel)
    (L : SpaceTimeModel ≃L[ℝ] SpaceTimeModel) :
    let F := nullAreaGraphProjection ∘ H.actualBeamBoxWrite R t a p z₀ L
    let D := {c : SpaceModel |
      let b := rayParameterFrame.symm c
      let e := extChartAt LabelPlaneModel a
      b.2 ∈ e.target ∧ H.admittedRay x₀ hR t (e.symm b.2) b.1 ∧
        (b.1,e.symm b.2) ∉ H.openRayParameters x₀ hR t ∧
        H.sphereRayEndpoint R t (b.1,e.symm b.2) ∈ (extChartAt STModel p).source}
    volume (F '' D) = 0 := by
  dsimp only
  apply nullArea_null_subset_projected
  · have hn := H.actualBeamBox_terminalParameters_null (x₀:=x₀) (hR:=hR) (t:=t) hs a
    apply measure_mono_null _ hn
    intro c hc
    exact ⟨hc.1,hc.2.1,hc.2.2.1⟩
  · intro c hc
    have hh := H.actualBeamBoxWrite_smooth hs a p z₀ L hc.1 hc.2.1 hc.2.2.2
    exact nullAreaGraphProjection.contDiff.contDiffAt.comp c hh

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualBeamBox_terminal_image_null
