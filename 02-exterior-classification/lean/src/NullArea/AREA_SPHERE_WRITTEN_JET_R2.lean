import NULL_AREA_SPHERE_TRUE_DENSITY_R2
import RAY_ACTUAL_NORMAL_START_R3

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

namespace ClassificationInput
variable (H : ClassificationInput (M:=M) (S:=S)) {R : ℝ}

def raySphereWrite (p : M) (a : ActualEndUnitSphere) (t : ℝ) (z : LabelPlane) : SpaceTimeModel :=
  H.tailWrite p (t,R • writtenSphereLabel a z)

theorem raySphereWrite_jet (hR : H.R < R) (p : M) (a : ActualEndUnitSphere) (t : ℝ)
    {z : LabelPlane} (hz : z ∈ (extChartAt LabelPlaneModel a).target)
    (hp : H.tailSweep (t,R • writtenSphereLabel a z) ∈ (extChartAt STModel p).source) :
    ContDiffAt ℝ (1+1) (H.raySphereWrite (R:=R) p a t) z ∧
      ∀ v, fderiv ℝ (H.raySphereWrite (R:=R) p a t) z v =
        H.tubeJ p (t,R • writtenSphereLabel a z)
          (R • fderiv ℝ (writtenSphereLabel a) z v) := by
  let J := fun b : LabelPlane => (t,R • writtenSphereLabel a b)
  have hu : H.R < ‖(J z).2‖ :=
    hR.trans_eq (H.actualSphereRadius_eq hR ((extChartAt LabelPlaneModel a).symm z)).symm
  have hj := writtenSphereLabel_smooth a hz
  have hJ : ContDiffAt ℝ (1+1) J z := contDiffAt_const.prodMk (hj.const_smul R)
  have hW : ContDiffAt ℝ (1+1) (H.tailWrite p) (J z) :=
    (H.tailWrite_smooth hu hp).of_le (by simp)
  refine ⟨hW.comp z hJ,?_⟩
  have hder := ((hasFDerivAt_const t z).prodMk
    ((hj.differentiableAt (by decide)).hasFDerivAt.const_smul R))
  have hw := (hW.differentiableAt (by decide)).hasFDerivAt.comp z hder
  intro v
  change fderiv ℝ (H.tailWrite p ∘ J) z v = _
  rw [hw.fderiv]
  change fderiv ℝ (H.tailWrite p) (J z) (0,R • fderiv ℝ (writtenSphereLabel a) z v) = _
  rfl

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.raySphereWrite_jet
