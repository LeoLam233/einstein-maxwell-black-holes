import TOD6_WEIGHTED_LABEL_FIBER_CAP
import TOD6_ACTUAL_RAY_FIBER_CAP
import TOD6_ACTUAL_SPHERE_CELL_DENSITY_R2
import NULL_AREA_SPHERE_DENSITY_POSITIVE_R2
import RAY_ACTUAL_OPEN_PARAMETERS_BOREL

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
open ActualSphereRay
variable (H : ClassificationInput (M:=M) (S:=S))

/-- Each whole true label cell satisfies its own physical area cap.
Absolute integrability of the signed ray family is used precisely
to pass to almost every entire open fibre. -/
theorem actualRay_area_variation_labelCap {x₀ : H.outside} {R : ℝ} {hR : H.R < R}
    {t : ℝ} (hs : H.GoodSphere R) (a₀ a : ActualEndUnitSphere)
    {C K : Set ActualEndUnitSphere} (hC : MeasurableSet C) (hK : IsCompact K)
    (hCK : C ⊆ K) (hKS : K ⊆ (extChartAt LabelPlaneModel a).source)
    {φ : M → ℝ} (hφ : ContMDiff STModel 𝓘(ℝ) ∞ φ) (hSupp : support φ ⊆ H.rayRegion R)
    (hRange : ∀ x, φ x ∈ Icc (0:ℝ) 1) :
    let e := extChartAt LabelPlaneModel a
    let A := e '' C
    let ρ := H.raySphereDensity (R:=R) a t
    let ν := (volume : Measure LabelPlane).restrict A
    let u := fun z : LabelPlane => (e.symm z)
    let cost := fun z s =>
      let D := fun v => canonicalPositionGram H R t v (u z)
        (fderiv ℝ (writtenSphereLabel a) z (labelAxis 0))
        (fderiv ℝ (writtenSphereLabel a) z (labelAxis 1))
      normalizedRayArea D s * deriv (fun v => φ (H.sphereRayEndpoint R t (v,u z))) s
    let fibre := fun z : LabelPlane => {s : ℝ | (s,u z) ∈ H.openRayParameters x₀ hR t}
    let w := fun p : LabelPlane × ℝ => (fibre p.1).indicator (cost p.1) p.2
    Integrable (fun p => ρ p.1 * w p) (ν.prod volume) →
      (∫ p, ρ p.1 * w p ∂ν.prod volume) ∈ Icc (0:ℝ) (H.actualSphereArea hs a₀ C).toReal := by
  let e := extChartAt LabelPlaneModel a
  let A := e '' C
  let ρ := H.raySphereDensity (R:=R) a t
  let ν := (volume : Measure LabelPlane).restrict A
  let u := fun z : LabelPlane => e.symm z
  let cost := fun z s =>
    let D := fun v => canonicalPositionGram H R t v (u z)
      (fderiv ℝ (writtenSphereLabel a) z (labelAxis 0))
      (fderiv ℝ (writtenSphereLabel a) z (labelAxis 1))
    normalizedRayArea D s * deriv (fun v => φ (H.sphereRayEndpoint R t (v,u z))) s
  let fibre := fun z : LabelPlane => {s : ℝ | (s,u z) ∈ H.openRayParameters x₀ hR t}
  let w := fun p : LabelPlane × ℝ => (fibre p.1).indicator (cost p.1) p.2
  change Integrable (fun p => ρ p.1 * w p) (ν.prod volume) → _
  intro hI
  obtain ⟨hρ,hArea⟩ := H.actualSphereArea_chartCell_density hs a₀ a t hC hK hCK hKS
  have hA : MeasurableSet A := nullArea_regular_image_borel (nullAreaRealExtOpenChart a) hC (hCK.trans hKS)
  have hFibre (z : LabelPlane) : MeasurableSet (fibre z) := by
    have hm := H.openRayParameters_measurable (x₀:=x₀) (hR:=hR) (time:=t) hs
    exact hm.preimage (measurable_id.prodMk measurable_const)
  have hBounds : ∀ᵐ z ∂ν, (∫ s : ℝ, w (z,s)) ∈ Icc (0:ℝ) 1 := by
    filter_upwards [ae_restrict_mem hA,hI.prod_right_ae] with z hz hi
    have hzT : z ∈ e.target := by
      obtain ⟨y,hy,rfl⟩ := hz
      exact e.map_source (hKS (hCK hy))
    have hp : 0 < ρ z := H.raySphereDensity_positive hs a t hzT
    have h01 : IntegrableOn (cost z) (fibre z) := by
      have hi' := hi.const_mul (ρ z)⁻¹
      apply (integrable_indicator_iff (hFibre z)).mp
      apply hi'.congr
      apply Eventually.of_forall
      intro s
      change (ρ z)⁻¹ * (ρ z * (fibre z).indicator (cost z) s) = _
      rw [← mul_assoc,inv_mul_cancel₀ hp.ne',one_mul]
    change (∫ s, (fibre z).indicator (cost z) s) ∈ Icc (0:ℝ) 1
    rw [integral_indicator (hFibre z)]
    exact H.actualRay_area_variation_fiber (x₀:=x₀) (hR:=hR) (t:=t) hs a hzT hφ hSupp hRange h01
  have hResult := nullArea_weighted_label_fiber_cap ν hρ
    (Eventually.of_forall (fun _ => Real.sqrt_nonneg _)) hI hBounds
  change (∫ p, ρ p.1 * w p ∂ν.prod volume) ∈ Icc (0:ℝ) (H.actualSphereArea hs a₀ C).toReal
  rwa [hArea] at hResult

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualRay_area_variation_labelCap
