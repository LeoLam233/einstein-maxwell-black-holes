import NULL_AREA_ACTUAL_BEAM_BOX_BOREL_R3
import NULL_AREA_ACTUAL_BEAM_BOX_WRITE_R2
import NULL_AREA_BEAM_REGULAR_BOREL
import NULL_AREA_PROJECTED_BEAM_DET_R3
import NULL_AREA_AREA_FORMULA_R3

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

/-- The critical projected image of the real open beam inside the
chosen physical box is null. The full ordinary area-formula
upper estimate is applied to the actual projected chart map. -/
theorem actualBeamBox_critical_image_null {x₀ : H.outside}
    {R : ℝ} {hR : H.R < R} {t : ℝ} (hs : H.GoodSphere R)
    (a : ActualEndUnitSphere) (p : M) (z₀ : SpaceTimeModel)
    (L : SpaceTimeModel ≃L[ℝ] SpaceTimeModel) {W : Set M} (hW : MeasurableSet W)
    (hWp : W ⊆ (extChartAt STModel p).source) :
    let F := nullAreaGraphProjection ∘ H.actualBeamBoxWrite R t a p z₀ L
    let A := {c : SpaceModel |
      let b := rayParameterFrame.symm c
      let e := extChartAt LabelPlaneModel a
      b.2 ∈ e.target ∧ (b.1,e.symm b.2) ∈ H.openRayParameters x₀ hR t ∧
        H.sphereRayEndpoint R t (b.1,e.symm b.2) ∈ W}
    volume (F '' {x ∈ A | (fderiv ℝ F x).det = 0}) = 0 := by
  dsimp only
  let F := nullAreaGraphProjection ∘ H.actualBeamBoxWrite R t a p z₀ L
  let A := {c : SpaceModel |
    let b := rayParameterFrame.symm c
    let e := extChartAt LabelPlaneModel a
    b.2 ∈ e.target ∧ (b.1,e.symm b.2) ∈ H.openRayParameters x₀ hR t ∧
      H.sphereRayEndpoint R t (b.1,e.symm b.2) ∈ W}
  have hA : MeasurableSet A := H.actualBeamBox_openParameters_measurable hs a hW
  have hC : MeasurableSet {x ∈ A | (fderiv ℝ F x).det = 0} :=
    hA.inter (measurableSet_eq_fun (nullArea_projectedDet_measurable F) measurable_const)
  apply rayFlux_critical_image_null volume (f':=fderiv ℝ F) hC
  · intro c hc
    have hpar := hc.1
    have had := physicalRayCut_open_admitted hs hpar.2.1.1 hpar.2.1.2
    have hh := H.actualBeamBoxWrite_smooth hs a p z₀ L hpar.1 had (hWp hpar.2.2)
    have hDiff : ContDiffAt ℝ (1+1) F c := nullAreaGraphProjection.contDiff.contDiffAt.comp c hh
    exact (hDiff.differentiableAt (by decide)).hasFDerivAt.hasFDerivWithinAt
  · exact fun _ hx => hx.2

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualBeamBox_critical_image_null
