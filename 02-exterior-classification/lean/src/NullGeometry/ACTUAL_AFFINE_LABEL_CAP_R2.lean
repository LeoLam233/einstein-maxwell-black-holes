import TOD6_ACTUAL_LABEL_CAP
import TOD6_ACTUAL_CELL_LABELTIME_R3
import TOD6_ACTUAL_OPEN_CELL_SIGNED_FLUX_R2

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

theorem actualRay_area_variation_affineLabelCap {x₀ : H.outside} {R : ℝ} {hR : H.R < R}
    {t : ℝ} (hs : H.GoodSphere R) (a₀ a : ActualEndUnitSphere)
    {C K : Set ActualEndUnitSphere} (hC : MeasurableSet C) (hK : IsCompact K)
    (hCK : C ⊆ K) (hKS : K ⊆ (extChartAt LabelPlaneModel a).source)
    {φ : M → ℝ} (hφ : ContMDiff STModel 𝓘(ℝ) ∞ φ) (hSupp : support φ ⊆ H.rayRegion R)
    (hRange : ∀ x, φ x ∈ Icc (0:ℝ) 1) :
    let D := H.actualBeamBox_openCell (x₀:=x₀) hR t a C univ
    let v := H.actualBeamBox_cutoffCost R t a 1 φ
    IntegrableOn v D →
      (∫ c in D, v c) ∈ Icc (0:ℝ) (H.actualSphereArea hs a₀ C).toReal := by
  let e := extChartAt LabelPlaneModel a
  let D := H.actualBeamBox_openCell (x₀:=x₀) hR t a C univ
  let v := H.actualBeamBox_cutoffCost R t a 1 φ
  let E := fun c : SpaceModel => ((rayParameterFrame.symm c).2,(rayParameterFrame.symm c).1)
  let A := e '' C
  let J := fun z : LabelPlane => {s : ℝ | (s,e.symm z) ∈ H.openRayParameters x₀ hR t}
  let ρ := H.raySphereDensity (R:=R) a t
  let ν := (volume : Measure LabelPlane).restrict A
  let cost := fun z s =>
    let a₀ := e.symm z
    let D' := fun u => canonicalPositionGram H R t u a₀
      (fderiv ℝ (writtenSphereLabel a) z (labelAxis 0))
      (fderiv ℝ (writtenSphereLabel a) z (labelAxis 1))
    normalizedRayArea D' s * deriv (fun u => φ (H.sphereRayEndpoint R t (u,a₀))) s
  let f := fun p : LabelPlane × ℝ => cost p.1 p.2 * ρ p.1
  let g := fun p : LabelPlane × ℝ => (J p.1).indicator (fun s => f (p.1,s)) p.2
  have he : v = f ∘ E := by
    funext c
    let q := rayParameterFrame.symm c
    have hq : rayParameterFrame.symm c = q := rfl
    change H.actualBeamBox_cutoffCost R t a 1 φ c = f (E c)
    unfold actualBeamBox_cutoffCost E
    rw [hq]
    rcases q with ⟨s,z⟩
    dsimp only [f,cost]
    simp only [Pi.one_apply,one_mul]
    let a₀ := e.symm z
    let A := fun u : ℝ => canonicalPositionGram H R t u a₀
      (fderiv ℝ (writtenSphereLabel a) z (labelAxis 0))
      (fderiv ℝ (writtenSphereLabel a) z (labelAxis 1))
    let g := fun u : ℝ => φ (H.sphereRayEndpoint R t (u,a₀))
    change normalizedRayArea A s * ρ z * deriv g s = normalizedRayArea A s * deriv g s * ρ z
    ring
  have hg : g = fun p : LabelPlane × ℝ => ρ p.1 * (J p.1).indicator (cost p.1) p.2 := by
    funext p
    change (J p.1).indicator (fun s => cost p.1 s * ρ p.1) p.2 = _
    by_cases hp : p.2 ∈ J p.1
    · rw [indicator_of_mem hp,indicator_of_mem hp,mul_comm]
    · rw [indicator_of_notMem hp,indicator_of_notMem hp,mul_zero]
  obtain ⟨hi,hInt⟩ := H.actualBeamBox_openCell_labelTime (x₀:=x₀) (hR:=hR) (t:=t) hs a hC
    (hCK.trans hKS) f
  change (IntegrableOn (f ∘ E) D ↔ Integrable g (ν.prod volume)) at hi
  change (∫ c in D, (f ∘ E) c) = ∫ p, g p ∂ν.prod volume at hInt
  change IntegrableOn v D → (∫ c in D, v c) ∈ Icc (0:ℝ) _
  intro hI
  rw [he] at hI ⊢
  rw [hInt,hg]
  have hI' := hi.mp hI
  rw [hg] at hI'
  exact H.actualRay_area_variation_labelCap hs a₀ a hC hK hCK hKS hφ hSupp hRange hI'

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualRay_area_variation_affineLabelCap
