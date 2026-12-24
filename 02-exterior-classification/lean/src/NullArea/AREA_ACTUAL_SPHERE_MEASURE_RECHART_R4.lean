import NULL_AREA_SPHERE_RECHART_JET_R2
import NULL_AREA_SPHERE_DENSITY_CHANGE_TOPO
import NULL_AREA_SPHERE_DENSITY_POSITIVE_R2
import NULL_AREA_WRITTEN_OVERLAP_MEASURE_R2
import NULL_AREA_MEASURE_ATLAS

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

namespace ClassificationInput
variable (H : ClassificationInput (M:=M) (S:=S)) {R : ℝ}

def raySphereTangentMap (a : ActualEndUnitSphere) (t : ℝ) (z : LabelPlane) :
    LabelPlane →L[ℝ] TVec (H.tailSweep (t,R • writtenSphereLabel a z)) :=
  (H.tailSpatial t (R • writtenSphereLabel a z)).comp (R • fderiv ℝ (writtenSphereLabel a) z)

theorem raySphereDensity_pair_matrix (hs : H.GoodSphere R) (a : ActualEndUnitSphere) (t : ℝ)
    {z : LabelPlane} (hz : z ∈ (extChartAt LabelPlaneModel a).target) :
    H.raySphereDensity (R:=R) a t z =
      Real.sqrt |(spherePairMatrixTopo (H.g (H.tailSweep (t,R • writtenSphereLabel a z)))
        (H.raySphereTangentMap (R:=R) a t z)).det| := by
  let B := H.g (H.tailSweep (t,R • writtenSphereLabel a z))
  let L := H.raySphereTangentMap (R:=R) a t z
  have hD : (spherePairMatrixTopo B L).det =
      rayGramDet (B (L (labelAxis 0)) (L (labelAxis 0)))
        (B (L (labelAxis 0)) (L (labelAxis 1))) (B (L (labelAxis 1)) (L (labelAxis 1))) := by
    rw [Matrix.det_fin_two]
    simp only [spherePairMatrixTopo,Matrix.of_apply,rayGramDet]
    rw [actualMetric_symmetry H.g H.lorentz _ (L (labelAxis 1)) (L (labelAxis 0))]
  have hp := H.raySphereDensity_positive hs a t hz
  let D := rayGramDet (B (L (labelAxis 0)) (L (labelAxis 0)))
    (B (L (labelAxis 0)) (L (labelAxis 1))) (B (L (labelAxis 1)) (L (labelAxis 1)))
  change 0 < Real.sqrt D at hp
  change Real.sqrt D = Real.sqrt |(spherePairMatrixTopo B L).det|
  rw [show (spherePairMatrixTopo B L).det = D from hD,abs_of_nonneg (Real.sqrt_pos.mp hp).le]

/-- The same initial induced area density transforms by the true
two-dimensional label transition derivative, without changing time or
the selected physical sphere. -/
theorem raySphereDensity_rechart (hs : H.GoodSphere R) (a b y : ActualEndUnitSphere) (t : ℝ)
    (ha : y ∈ (extChartAt LabelPlaneModel a).source)
    (hb : y ∈ (extChartAt LabelPlaneModel b).source) :
    let z := extChartAt LabelPlaneModel a y
    let z' := extChartAt LabelPlaneModel b y
    H.raySphereDensity (R:=R) a t z =
      |(fderiv ℝ (labelRechart a b) z).det| * H.raySphereDensity (R:=R) b t z' := by
  let e := extChartAt LabelPlaneModel a
  let f := extChartAt LabelPlaneModel b
  let z := e y
  let z' := f y
  let J := fderiv ℝ (labelRechart a b) z
  have ha' : z ∈ e.target := e.map_source ha
  have hb' : z' ∈ f.target := f.map_source hb
  have hLa : writtenSphereLabel a z = y.val := congrArg Subtype.val (e.left_inv ha)
  have hLb : writtenSphereLabel b z' = y.val := congrArg Subtype.val (f.left_inv hb)
  have hL := (labelRechart_jet a b y ha hb).2.2
  change H.raySphereDensity (R:=R) a t z = |J.det| * H.raySphereDensity (R:=R) b t z'
  rw [H.raySphereDensity_pair_matrix hs a t ha',H.raySphereDensity_pair_matrix hs b t hb']
  unfold raySphereTangentMap
  rw [hLa,hLb,hL]
  have hEq :
      (H.tailSpatial t (R • y.val)).comp (R • ((fderiv ℝ (writtenSphereLabel b) z').comp J)) =
      ((H.tailSpatial t (R • y.val)).comp (R • fderiv ℝ (writtenSphereLabel b) z')).comp J := by
    ext w
    rfl
  rw [hEq,spherePairDensityTopo_comp]

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.raySphereDensity_pair_matrix
#print axioms EMClassification.ClassificationInput.raySphereDensity_rechart
