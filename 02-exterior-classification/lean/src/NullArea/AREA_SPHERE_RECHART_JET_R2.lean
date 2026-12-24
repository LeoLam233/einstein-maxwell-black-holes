import NULL_AREA_SPHERE_DENSITY_CHANGE_R2

open Set Filter Function
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section

local instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2+1) :=
  ⟨finrank_euclideanSpace_fin⟩

/-- The genuine transition between the two stereographic charts. -/
def labelRechart (a b : ActualEndUnitSphere) : LabelPlane → LabelPlane :=
  extChartAt LabelPlaneModel b ∘ (extChartAt LabelPlaneModel a).symm

theorem labelRechart_jet (a b y : ActualEndUnitSphere)
    (ha : y ∈ (extChartAt LabelPlaneModel a).source)
    (hb : y ∈ (extChartAt LabelPlaneModel b).source) :
    let z := extChartAt LabelPlaneModel a y
    let z' := extChartAt LabelPlaneModel b y
    labelRechart a b z = z' ∧ ContDiffAt ℝ (1+1) (labelRechart a b) z ∧
      fderiv ℝ (writtenSphereLabel a) z =
        (fderiv ℝ (writtenSphereLabel b) z').comp (fderiv ℝ (labelRechart a b) z) := by
  let e := extChartAt LabelPlaneModel a
  let f := extChartAt LabelPlaneModel b
  let z := e y
  let z' := f y
  have hA : z ∈ e.target := e.map_source ha
  have hB : z' ∈ f.target := f.map_source hb
  have hy : e.symm z = y := e.left_inv ha
  have hT : labelRechart a b z = z' := congrArg f hy
  have hEa : ContMDiffAt LabelPlaneModel LabelPlaneModel (1+1) e.symm z :=
    (contMDiffOn_extChartAt_symm a).contMDiffAt ((isOpen_extChartAt_target a).mem_nhds hA)
  have hFb : ContMDiffAt LabelPlaneModel LabelPlaneModel (1+1) f y :=
    contMDiffAt_extChartAt' (by simpa only [extChartAt_source] using hb)
  have hJ : ContDiffAt ℝ (1+1) (labelRechart a b) z :=
    ((hy.symm ▸ hFb).comp z hEa).contDiffAt
  have hEq : writtenSphereLabel b ∘ labelRechart a b =ᶠ[𝓝 z] writtenSphereLabel a := by
    have hc := (continuousOn_extChartAt_symm a).continuousAt ((isOpen_extChartAt_target a).mem_nhds hA)
    have hnb : f.source ∈ 𝓝 (e.symm z) := (isOpen_extChartAt_source b).mem_nhds (hy.symm ▸ hb)
    filter_upwards [hc.eventually hnb] with w hw
    change (f.symm (f (e.symm w))).val = (e.symm w).val
    exact congrArg Subtype.val (f.left_inv hw)
  have hd := (writtenSphereLabel_smooth b hB).differentiableAt (by decide)
  have hd' : HasFDerivAt (writtenSphereLabel b) (fderiv ℝ (writtenSphereLabel b) z')
      (labelRechart a b z) := hT.symm ▸ hd.hasFDerivAt
  have hD : HasFDerivAt (writtenSphereLabel b ∘ labelRechart a b)
      ((fderiv ℝ (writtenSphereLabel b) z').comp (fderiv ℝ (labelRechart a b) z)) z :=
    hd'.comp z (hJ.differentiableAt (by decide)).hasFDerivAt
  exact ⟨hT,hJ,(hD.congr_of_eventuallyEq hEq.symm).fderiv⟩

end
end EMClassification
#print axioms EMClassification.labelRechart_jet
