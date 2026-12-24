import TOD6_ACTUAL_OPEN_CELL_SIGNED_FLUX_R2
import TOD6_ACTUAL_REGULAR_LABEL_COVERAGE_R3
import TOD6_ACTUAL_LABEL_IMAGE_SUBSET_R2
import TOD6_ACTUAL_LABEL_AFFINE_DISJOINT_R2
import TOD6_ACTUAL_GRAPH_BASE_SUPPORT_R3
import TOD6_GRAPH_LABEL_SUMS_WHOLE_R2
import TOD6_ACTUAL_PHYSICAL_GRAPH_INTEGRABLE
import TOD6_ACTUAL_CUTOFF_FIELD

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
variable (H : ClassificationInput (M:=M) (S:=S))

/-- The compact true scalar-test graph flux equals the signed sum
over actual sphere label cells, and the corresponding absolute
integrals sum to the absolute graph flux. -/
theorem actualGraphBox_cutoff_flux_label_sums {x₀ : H.outside}
    {R : ℝ} {hR : H.R < R} {t : ℝ} (hs : H.GoodSphere R)
    (a : ℕ → ActualEndUnitSphere) (C : ℕ → Set ActualEndUnitSphere)
    (hC : ∀ n, C n ⊆ (extChartAt LabelPlaneModel (a n)).source)
    (hmC : ∀ n, MeasurableSet (C n)) (hCd : Pairwise (Disjoint on C))
    (hCov : (⋃ n, C n) = univ)
    (p : M) (z₀ : SpaceTimeModel) (L : SpaceTimeModel ≃L[ℝ] SpaceTimeModel)
    {A : Set (ℝ × SpaceModel)} (hA : IsOpen A) {W : Set M}
    (hW : MeasurableSet W) (hU : W ⊆ H.rayRegion R)
    {b : SpaceModel → ℝ} {K : NNReal} (hb : LipschitzWith K b)
    (hBox : let e := extChartAt STModel p
      let J := fluxBoxFrame 1 (by norm_num)
      let Φ := fun q : ℝ × SpaceModel => e.symm (z₀+L (J q))
      W ⊆ Φ '' A ∧
      (∀ q ∈ A, z₀+L (J q) ∈ e.target) ∧
      (∀ q ∈ A, Φ q ∈ frontier (H.spherePast hR t) ↔ q.1 = b q.2) ∧
      (∀ q ∈ A, FutureTimelike H.g H.timeDirection (Φ q)
        (chartBackward p (Φ q) (L (eAxis 0)))))
    {w φ : M → ℝ} (hw : ContMDiff STModel 𝓘(ℝ) ∞ w) (hφ : ContMDiff STModel 𝓘(ℝ) ∞ φ)
    (hK : HasCompactSupport w) (hSupp : tsupport w ⊆ W) :
    let e := extChartAt STModel p
    let J := fluxBoxFrame 1 (by norm_num)
    let F := fun y : SpaceTimeModel => z₀+L y
    let X := e.symm ∘ F
    let G := nullFluxBoxMetric (coordTensor H.g p) z₀ L
    let Xb := fun y : SpaceModel => J (b y,y)
    let V := (F ⁻¹' e.target).indicator (fun y => w (X y) • chartGradient G (φ ∘ X) y)
    let v := nullAreaGraphFluxDensity b (chartVolumeDensity G ∘ Xb) (fun y => J.symm (V (Xb y)))
    let D := fun n => H.actualBeamBox_openCell (x₀:=x₀) hR t (a n) (C n) W
    let cost := fun n => H.actualBeamBox_cutoffCost R t (a n) w φ
    (∀ n, IntegrableOn (cost n) (D n)) ∧
    HasSum (fun n => ∫ c in D n, cost n c) (∫ y, v y) ∧
    HasSum (fun n => ∫ c in D n, |cost n c|) (∫ y, |v y|) := by
  let e := extChartAt STModel p
  let J := fluxBoxFrame 1 (by norm_num)
  let F := L.toHomeomorph.trans (Homeomorph.addLeft z₀)
  let X := e.symm ∘ F
  let Φ := X ∘ J
  let G := nullFluxBoxMetric (coordTensor H.g p) z₀ L
  let Xb := fun y : SpaceModel => J (b y,y)
  let V₀ := fun y => w (X y) • chartGradient G (φ ∘ X) y
  let V := (F ⁻¹' e.target).indicator V₀
  let v := nullAreaGraphFluxDensity b (chartVolumeDensity G ∘ Xb) (fun y => J.symm (V (Xb y)))
  let D := fun n => H.actualBeamBox_openCell (x₀:=x₀) hR t (a n) (C n) W
  let P := fun n => nullAreaGraphProjection ∘ H.actualBeamBoxWrite R t (a n) p z₀ L
  let N := fun n => P n '' {c ∈ D n | (fderiv ℝ (P n) c).det ≠ 0}
  let cost := fun n => H.actualBeamBox_cutoffCost R t (a n) w φ
  let B := {y | (b y,y) ∈ A ∧ Φ (b y,y) ∈ W}
  have hSrc : W ⊆ e.source := by
    intro y hy
    obtain ⟨q,hq,rfl⟩ := hBox.1 hy
    exact e.map_target (hBox.2.1 q hq)
  have hV₀ (z : SpaceTimeModel) (hz : V₀ z ≠ 0) : X z ∈ W := by
    apply hSupp (subset_closure _)
    intro hn
    apply hz
    change w (X z) • _ = 0
    rw [hn,zero_smul]
  obtain ⟨hBm,hBs⟩ := nullArea_physical_graphBase_support p z₀ L G hA hW hb.continuous V₀
    ⟨hBox.1,hBox.2.1,hV₀⟩
  obtain ⟨hCpt,hReg,hVS,hVD,_⟩ := nullArea_actual_affine_cutoffField H.g H.g_smooth H.lorentz
    hw hφ hK p z₀ L (hSupp.trans hSrc)
  have hv : Integrable v := nullArea_actual_physical_graphFlux_integrable H.g H.g_smooth H.lorentz p z₀ L
    hCpt hVS hReg hVD hb
  have hAbs (n : ℕ) := H.actualBeamBox_openCell_signedFlux (x₀:=x₀) hs (a n) p z₀ L (hmC n)
    hW hb hBox hφ hv
  have hNm (n : ℕ) : MeasurableSet (N n) := (hAbs n).2.2.2
  have hSub (n : ℕ) : N n ⊆ B := (image_mono inter_subset_left).trans
    (H.actualGraphBox_labelImage_subset (x₀:=x₀) hs (a n) (hmC n) p z₀ L hW hBox)
  have hDis : Pairwise (Disjoint on N) := by
    have h := H.actualGraphBox_label_affine_images_disjoint (x₀:=x₀) hs a C hCd hmC p z₀ L hW hBox
    intro i j hij
    exact (h hij).mono (image_mono inter_subset_left) (image_mono inter_subset_left)
  have hNull : volume (B \ ⋃ n, N n) = 0 :=
    H.actualGraphBox_regular_label_coverage (x₀:=x₀) hs a C hC hCov p z₀ L hW
      ⟨hSrc,hU,hBox.2.1,hBox.2.2.1⟩
  exact ⟨fun n => (hAbs n).1,nullArea_graphLabel_sums_whole volume hBm N hNm hDis hSub hNull v hv hBs
    (fun n => ∫ c in D n, cost n c) (fun n => ∫ c in D n, |cost n c|)
    (fun n => (hAbs n).2.1) (fun n => (hAbs n).2.2.1)⟩

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualGraphBox_cutoff_flux_label_sums
