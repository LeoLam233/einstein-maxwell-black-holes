import NULL_AREA_WRITTEN_START_SPHERE_DENSITY_R2
import RAY_ACTUAL_AREA_MONOTONE_COMPLETE_R2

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
namespace ClassificationInput.ActualSphereRay
variable {H : ClassificationInput (M:=M) (S:=S)} {x₀ : H.outside}
  {R : ℝ} {hR : H.R < R} {E : H.ActualSphereRay x₀ hR}
  {s : ℝ} {k : SpaceTimeModel} {f : PhaseMap M}

/-- The actual initial area density is positive in each real label
chart and normalizes the canonical focusing area. No extra initial
Gram hypothesis is imposed on the original shot. -/
theorem Shot.actualLabelArea_monotone (h : E.Shot E.start s k f) (hs : H.GoodSphere R)
    (a : ActualEndUnitSphere) (z : LabelPlane)
    (hz : z ∈ (extChartAt LabelPlaneModel a).target)
    (ha : writtenSphereLabel a z = E.final.val) :
    let W := fun i => fderiv ℝ (writtenSphereLabel a) z (labelAxis i)
    let D := fun t => canonicalPositionGram H R E.time t E.final (W 0) (W 1)
    let A := normalizedRayArea D
    Real.sqrt (D 0) = H.raySphereDensity (R:=R) a E.time z ∧ 0 < D 0 ∧
      A 0 = 1 ∧ AntitoneOn A (Icc 0 s) ∧ ∀ t ∈ Icc 0 s, 0 ≤ A t ∧ A t ≤ 1 := by
  let W := fun i => fderiv ℝ (writtenSphereLabel a) z (labelAxis i)
  let D := fun t => canonicalPositionGram H R E.time t E.final (W 0) (W 1)
  have hW (i : Fin 2) : inner ℝ E.final.val (W i) = 0 := by
    rw [← ha]
    exact writtenSphereLabel_deriv_tangent a hz (labelAxis i)
  let p := H.coverPoint x₀ E.finish
  have hp : p ∈ (extChartAt STModel p).source := mem_extChartAt_source p
  have hRead : Real.sqrt (D 0) = H.raySphereDensity (R:=R) a E.time z := by
    change Real.sqrt (canonicalPositionGram H R E.time 0 E.final (W 0) (W 1)) = _
    rw [E.canonicalPositionGram_zero_read hs hp (hW 0) (hW 1)]
    exact E.writtenStartBeam_sphereDensity hs hp a z ha
  have h0 : 0 < D 0 := Real.sqrt_pos.mp (hRead.symm ▸ H.raySphereDensity_positive hs a E.time hz)
  exact ⟨hRead,h0,h.area_monotone hs Relation.ReflTransGen.refl (hW 0) (hW 1) h0⟩

end ClassificationInput.ActualSphereRay
end
end EMClassification
#print axioms EMClassification.ClassificationInput.ActualSphereRay.Shot.actualLabelArea_monotone
