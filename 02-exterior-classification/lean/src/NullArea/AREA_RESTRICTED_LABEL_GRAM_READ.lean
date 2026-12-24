import NULL_AREA_PROJECTED_BEAM_AXES_R2
import RAY_ACTUAL_POSITION_CANONICAL_R2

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

/-- Identifies the two-label geometric Gram determinant used in the
local flux with the canonical area whose monotonicity was checked
over the full affine interval. This holds at finite terminal times
as well as on the nonfocal open ray. -/
theorem nullArea_restrictedLabel_canonicalGram
    {H : ClassificationInput (M:=M) (S:=S)} {R t s : ℝ}
    {y : ActualEndUnitSphere} {p : M} {F : ℝ × SpaceModel → GeodesicState}
    (hF : ClassificationInput.ActualSphereRay.PositionBeamAt H R t s y p F) (hs : 0 ≤ s)
    (a : ActualEndUnitSphere) (z : LabelPlane)
    (hz : z ∈ (extChartAt LabelPlaneModel a).target) (hy : writtenSphereLabel a z = y.val) :
    let v := fun i => fderiv ℝ (writtenSphereLabel a) z (labelAxis i)
    let b : ℝ × LabelPlane := (s,z)
    let P := restrictedLabelBeam F a
    let U := fun i => fderiv ℝ P b (rayParameterFrame.symm ((EuclideanSpace.basisFun (Fin 3) ℝ) i))
    let B := chartB (coordTensor H.g p) (P b)
    ClassificationInput.ActualSphereRay.canonicalPositionGram H R t s y (v 0) (v 1) =
      rayGramDet (B (U 1) (U 1)) (B (U 1) (U 2)) (B (U 2) (U 2)) := by
  let v := fun i => fderiv ℝ (writtenSphereLabel a) z (labelAxis i)
  let b : ℝ × LabelPlane := (s,z)
  let P := restrictedLabelBeam F a
  let U := fun i => fderiv ℝ P b (rayParameterFrame.symm ((EuclideanSpace.basisFun (Fin 3) ℝ) i))
  let B := chartB (coordTensor H.g p) (P b)
  have hv (i : Fin 2) : inner ℝ y.val (v i) = 0 := by
    rw [← hy]
    exact writtenSphereLabel_deriv_tangent a hz (labelAxis i)
  have hD : DifferentiableAt ℝ F (b.1,writtenSphereLabel a b.2) := by
    simpa only [b,hy] using hF.smooth.differentiableAt (by decide)
  have hU (i : Fin 2) : U i.succ = (fderiv ℝ F (s,y.val) (0,v i)).1 := by
    change fderiv ℝ P b (rayParameterFrame.symm ((EuclideanSpace.basisFun (Fin 3) ℝ) i.succ)) = _
    rw [rayParameterFrame_label_axis,restrictedLabelBeam_fderiv F a hz hD]
    simp only [b,hy,v]
  change ClassificationInput.ActualSphereRay.canonicalPositionGram H R t s y (v 0) (v 1) =
    rayGramDet (B (U 1) (U 1)) (B (U 1) (U 2)) (B (U 2) (U 2))
  rw [hF.canonicalGram_eq hs (hv 0) (hv 1),show U 1 = _ from hU 0,show U 2 = _ from hU 1]
  have he : P b = (F (s,y.val)).1 := by change (F (s,writtenSphereLabel a z)).1 = _; rw [hy]
  simp only [ClassificationInput.ActualSphereRay.beamGram,B,he]

end
end EMClassification
#print axioms EMClassification.nullArea_restrictedLabel_canonicalGram
