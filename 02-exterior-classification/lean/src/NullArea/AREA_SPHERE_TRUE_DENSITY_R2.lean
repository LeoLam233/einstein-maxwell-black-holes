import NULL_AREA_ACTUAL_LABEL_GRAM
import DOC_ACTUAL_TAIL_SWEEP_SLOTS_R2

open Set Filter Function
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section

local instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2+1) :=
  ⟨finrank_euclideanSpace_fin⟩

def labelAxis (i : Fin 2) : LabelPlane := WithLp.toLp 2 (Pi.single i (1:ℝ))

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

namespace ClassificationInput
variable (H : ClassificationInput (M:=M) (S:=S)) {R : ℝ}

/-- The area density of the genuine induced two-metric of the actual
translated sphere, written in a stereographic coordinate patch. -/
def raySphereDensity (a : ActualEndUnitSphere) (t : ℝ) (z : LabelPlane) : ℝ :=
  let u := R • writtenSphereLabel a z
  let J := H.tailSpatial t u
  let U := fun i => J (R • fderiv ℝ (writtenSphereLabel a) z (labelAxis i))
  let B := H.g (H.tailSweep (t,u))
  Real.sqrt (rayGramDet (B (U 0) (U 0)) (B (U 0) (U 1)) (B (U 1) (U 1)))

theorem raySphereDensity_stationary (a : ActualEndUnitSphere) (hR : H.R < R)
    (s t : ℝ) (z : LabelPlane) :
    H.raySphereDensity (R:=R) a s z = H.raySphereDensity (R:=R) a t z := by
  let u := R • writtenSphereLabel a z
  have hu : H.R < ‖u‖ := hR.trans_eq
    (H.actualSphereRadius_eq hR ((extChartAt LabelPlaneModel a).symm z)).symm
  let U (i : Fin 2) := R • fderiv ℝ (writtenSphereLabel a) z (labelAxis i)
  have hpair (i j : Fin 2) :
      H.g (H.tailSweep (s,u)) (H.tailSpatial s u (U i)) (H.tailSpatial s u (U j)) =
      H.g (H.tailSweep (t,u)) (H.tailSpatial t u (U i)) (H.tailSpatial t u (U j)) :=
    (H.tailSpatial_metric s hu (U i) (U j)).trans (H.tailSpatial_metric t hu (U i) (U j)).symm
  let G (r : ℝ) (i j : Fin 2) :=
    H.g (H.tailSweep (r,u)) (H.tailSpatial r u (U i)) (H.tailSpatial r u (U j))
  change Real.sqrt (rayGramDet (G s 0 0) (G s 0 1) (G s 1 1)) =
    Real.sqrt (rayGramDet (G t 0 0) (G t 0 1) (G t 1 1))
  rw [show G s 0 0 = G t 0 0 from hpair 0 0,
    show G s 0 1 = G t 0 1 from hpair 0 1,show G s 1 1 = G t 1 1 from hpair 1 1]

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.raySphereDensity_stationary
