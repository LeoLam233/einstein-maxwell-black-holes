import NULL_AREA_SPHERE_DENSITY_POSITIVE_R2
import RAY_ACTUAL_NORMALIZED_AREA_R2

open Set Filter Function
open scoped Topology Manifold
namespace EMClassification
noncomputable section

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

attribute [local instance] actualPathCoverTopology
namespace ClassificationInput.ActualSphereRay

variable {H : ClassificationInput (M:=M) (S:=S)} {x₀ : H.outside}
  {R : ℝ} {hR : H.R < R} (E : H.ActualSphereRay x₀ hR)

/-- At affine time zero the two beam columns carry exactly the
physical initial sphere area in the same oriented label coordinates. -/
theorem writtenStartBeam_sphereDensity (hs : H.GoodSphere R) {p : M}
    (hp : H.coverPoint x₀ E.finish ∈ (extChartAt STModel p).source)
    (a : ActualEndUnitSphere) (z : LabelPlane) (hz : writtenSphereLabel a z = E.final.val) :
    let W := fun i => fderiv ℝ (writtenSphereLabel a) z (labelAxis i)
    Real.sqrt (beamGram H p (E.writtenStartBeam p) E.final.val (W 0) (W 1) 0) =
      H.raySphereDensity (R:=R) a E.time z := by
  dsimp only
  rw [E.writtenStartBeam_gram_read hs hp,E.finish_read]
  unfold raySphereDensity
  rw [← hz]

end ClassificationInput.ActualSphereRay
end
end EMClassification
#print axioms EMClassification.ClassificationInput.ActualSphereRay.writtenStartBeam_sphereDensity
