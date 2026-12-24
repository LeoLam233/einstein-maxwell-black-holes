import TOD6_ACTUAL_RAY_TRUNCATED_CAP
import NULL_AREA_ACTUAL_RAY_TRUNCATIONS
import NULL_AREA_FULL_FIBER_CAP_R3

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

/-- The normalized true open-fibre variation obeys the finite cap,
whether its supremum is realized, finite but missing, or infinite. -/
theorem actualRay_area_variation_fiber {x₀ : H.outside} {R : ℝ} {hR : H.R < R}
    {t : ℝ} (hs : H.GoodSphere R) (a : ActualEndUnitSphere)
    {z : LabelPlane} (hz : z ∈ (extChartAt LabelPlaneModel a).target)
    {φ : M → ℝ} (hφ : ContMDiff STModel 𝓘(ℝ) ∞ φ) (hSupp : support φ ⊆ H.rayRegion R)
    (hRange : ∀ x, φ x ∈ Icc (0:ℝ) 1) :
    let a₀ := (extChartAt LabelPlaneModel a).symm z
    let W := fun i => fderiv ℝ (writtenSphereLabel a) z (labelAxis i)
    let D := fun u => canonicalPositionGram H R t u a₀ (W 0) (W 1)
    let φray := fun u => φ (H.sphereRayEndpoint R t (u,a₀))
    let w := fun u => normalizedRayArea D u * deriv φray u
    let J : Set ℝ := {u | (u,a₀) ∈ H.openRayParameters x₀ hR t}
    IntegrableOn w J → (∫ u in J, w u) ∈ Icc (0:ℝ) 1 := by
  dsimp only
  intro hI
  obtain ⟨r,hm,h₀,hAd,hEq⟩ := actualRay_monotone_truncations (x₀:=x₀) (hR:=hR) (t:=t) hs
    ((extChartAt LabelPlaneModel a).symm z)
  rw [← hEq] at hI ⊢
  apply nullArea_full_fiber_cap h₀ hm _ hI
  intro n
  rcases hAd n with h | h
  · rw [h,intervalIntegral.integral_same]
    exact ⟨le_rfl,zero_le_one⟩
  · exact H.actualRay_area_variation_truncated hs a hz h hφ hSupp hRange

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualRay_area_variation_fiber
