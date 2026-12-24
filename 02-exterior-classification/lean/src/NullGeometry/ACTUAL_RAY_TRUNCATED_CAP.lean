import TOD6_ACTUAL_AREA_AC
import TOD6_ACTUAL_RAY_TEST_AC
import NULL_AREA_ACTUAL_RAY_INITIAL_ZERO_R2
import NULL_AREA_TRUNCATED_ANTITONE_R2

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
attribute [local instance] actualPathCoverTopology

namespace ClassificationInput
open ActualSphereRay
variable (H : ClassificationInput (M:=M) (S:=S))

/-- The exact finite-ray variation is between zero and one in the
normalized sphere density. This includes finite-cut one-sided
integration, without an extra terminal-zero assumption. -/
theorem actualRay_area_variation_truncated {x₀ : H.outside} {R : ℝ} {hR : H.R < R}
    {t r : ℝ} (hs : H.GoodSphere R) (a : ActualEndUnitSphere)
    {z : LabelPlane} (hz : z ∈ (extChartAt LabelPlaneModel a).target)
    (had : H.admittedRay x₀ hR t ((extChartAt LabelPlaneModel a).symm z) r)
    {φ : M → ℝ} (hφ : ContMDiff STModel 𝓘(ℝ) ∞ φ) (hSupp : support φ ⊆ H.rayRegion R)
    (hRange : ∀ x, φ x ∈ Icc (0:ℝ) 1) :
    let a₀ := (extChartAt LabelPlaneModel a).symm z
    let W := fun i => fderiv ℝ (writtenSphereLabel a) z (labelAxis i)
    let D := fun u => canonicalPositionGram H R t u a₀ (W 0) (W 1)
    let φray := fun u => φ (H.sphereRayEndpoint R t (u,a₀))
    (∫ u in (0:ℝ)..r, normalizedRayArea D u * deriv φray u) ∈ Icc (0:ℝ) 1 := by
  let A := (extChartAt LabelPlaneModel a).symm z
  let W := fun i => fderiv ℝ (writtenSphereLabel a) z (labelAxis i)
  let D := fun u => canonicalPositionGram H R t u A (W 0) (W 1)
  let φray := fun u => φ (H.sphereRayEndpoint R t (u,A))
  have hr := admittedRay_pos had
  have hAC := H.actualBeam_normalizedArea_AC hs a z hz had
  have hφAC := H.actualRayTest_AC hs a hz had hφ
  obtain ⟨E,ht,ha,k,f,hShot⟩ := had
  have hEA : writtenSphereLabel a z = E.final.val := congrArg Subtype.val ha.symm
  have hArea := hShot.actualLabelArea_monotone hs a z hz hEA
  rcases hArea with ⟨_,_,hInit,hAnt,hBound⟩
  rw [ht,ha] at hInit hAnt hBound
  exact nullArea_truncated_of_antitone hr.le (normalizedRayArea D) φray hAC hφAC hAnt
    (H.actualRayStart_test_zero hR t A φ hSupp) hInit (hBound r ⟨hr.le,le_rfl⟩).1
      (fun u _ => hRange _)

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualRay_area_variation_truncated
