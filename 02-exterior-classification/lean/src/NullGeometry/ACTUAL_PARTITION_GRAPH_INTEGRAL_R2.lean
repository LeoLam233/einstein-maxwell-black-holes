import TOD6_ACTUAL_CUTOFF_FIELD
import TOD6_ACTUAL_PARTITION_AFFINE_INTEGRAL
import TOD6_PHYSICAL_AFFINE_GRAPH_GAUSS_R2
import TOD6_SET_INTEGRAL_LOCALIZE

open Set Filter Function MeasureTheory
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
  [MeasurableSpace M] [BorelSpace M]
namespace ClassificationInput
variable (H : ClassificationInput (M:=M) (S:=S))

/-- One actual compact partition field integrates against the
genuine past set. The signed graph reads the same cutoff metric
gradient and the same affine volume density. -/
theorem actualNullAreaPartitionDivergence_graphIntegral {w φ : M → ℝ}
    (hw : ContMDiff STModel 𝓘(ℝ) ∞ w) (hφ : ContMDiff STModel 𝓘(ℝ) ∞ φ)
    (hK : HasCompactSupport w) (p : M) (z₀ : SpaceTimeModel)
    (L : SpaceTimeModel ≃L[ℝ] SpaceTimeModel) {P : Set M} (hP : MeasurableSet P)
    (hSrc : tsupport w ⊆ (extChartAt STModel p).source)
    {b : SpaceModel → ℝ} {K : NNReal} (hb : LipschitzWith K b)
    {b₀ b₁ : ℝ} (hB : ∀ x, b x ∈ Icc b₀ b₁)
    (hSide : let e := extChartAt STModel p
      let F := L.toHomeomorph.trans (Homeomorph.addLeft z₀)
      let X := e.symm ∘ F
      ∀ y ∈ F.symm '' (e '' tsupport w), X y ∈ P ↔ y 0 < b (nullAreaGraphProjection y)) :
    let e := extChartAt STModel p
    let F := L.toHomeomorph.trans (Homeomorph.addLeft z₀)
    let X := e.symm ∘ F
    let G := nullFluxBoxMetric (coordTensor H.g p) z₀ L
    let J := fluxBoxFrame 1 (by norm_num)
    let Xb := fun y : SpaceModel => J (b y,y)
    let V := (F ⁻¹' e.target).indicator (fun y => w (X y) • chartGradient G (φ ∘ X) y)
    (∫ x in P, H.actualNullAreaPartitionDivergence w φ x ∂H.actualLorentzVolume) =
      ∫ y, nullAreaGraphFluxDensity b (chartVolumeDensity G ∘ Xb) (fun y => J.symm (V (Xb y))) y := by
  classical
  let e := extChartAt STModel p
  let F := L.toHomeomorph.trans (Homeomorph.addLeft z₀)
  let X := e.symm ∘ F
  let G := nullFluxBoxMetric (coordTensor H.g p) z₀ L
  let O := F ⁻¹' e.target
  let C := F.symm '' (e '' tsupport w)
  let U := fun y => w (X y) • chartGradient G (φ ∘ X) y
  let V := O.indicator U
  let A := F ⁻¹' (e '' (P ∩ e.source))
  rcases nullArea_actual_affine_cutoffField H.g H.g_smooth H.lorentz hw hφ hK p z₀ L hSrc with
    ⟨hC,hCO,hSupp,hV,hGerm⟩
  have hMs : MeasurableSet e.source := (isOpen_extChartAt_source p).measurableSet
  have hA : MeasurableSet A :=
    (nullArea_regular_image_borel (nullAreaRealExtOpenChart p) (hP.inter hMs) inter_subset_right).preimage
      F.continuous.measurable
  have hAO : A ⊆ O := by
    intro y hy
    obtain ⟨q,hq,he⟩ := hy
    change F y ∈ e.target
    rw [← he]
    exact e.map_source hq.2
  have hPull (y : SpaceTimeModel) (hy : y ∈ O) : y ∈ A ↔ X y ∈ P := by
    constructor
    · rintro ⟨q,hq,he⟩
      change e.symm (F y) ∈ P
      rw [← he,e.left_inv hq.2]
      exact hq.1
    · intro hyP
      exact ⟨X y,⟨hyP,e.map_target hy⟩,e.right_inv hy⟩
  have hImage : X '' A = P ∩ e.source := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact ⟨(hPull _ (hAO hy)).mp hy,e.map_target (hAO hy)⟩
    · rintro ⟨hxP,hxS⟩
      let y := F.symm (e x)
      have hFy : F y = e x := F.apply_symm_apply _
      refine ⟨y,⟨x,⟨hxP,hxS⟩,hFy.symm⟩,?_⟩
      change e.symm (F y) = x
      rw [hFy,e.left_inv hxS]
  have hLocal := nullArea_setIntegral_support_congr H.actualLorentzVolume hP (hP.inter hMs)
    (H.actualNullAreaPartitionDivergence w φ) H.actualNullAreaPartitionDivergence_support
    (fun x hx => ⟨fun h => ⟨h,hSrc hx⟩,And.left⟩)
  rw [hLocal,← hImage]
  have hi : (∫ x in X '' A, H.actualNullAreaPartitionDivergence w φ x ∂H.actualLorentzVolume) =
      ∫ z in A, chartVolumeDensity G z * chartVectorDivergence G U z :=
    H.actualNullAreaPartitionDivergence_affine_integral hw hφ p z₀ L hA hAO
  dsimp only
  rw [hi]
  have hSide' (y : SpaceTimeModel) (hy : y ∈ C) :
      y ∈ A ↔ y 0 < b (nullAreaGraphProjection y) :=
    (hPull y (hCO hy)).trans (hSide y hy)
  have hGauss := nullArea_physical_affine_graphGauss H.g H.g_smooth H.lorentz p z₀ L hb hB
    hC hA hCO hSupp hV hSide'
  let J := fluxBoxFrame 1 (by norm_num)
  let Xb := fun y : SpaceModel => J (b y,y)
  change (∫ z in A, chartVolumeDensity G z * chartVectorDivergence G U z) =
    (∫ y, nullAreaGraphFluxDensity b (chartVolumeDensity G ∘ Xb) (fun y => J.symm (V (Xb y))) y)
  trans (∫ z in A, chartVolumeDensity G z * chartVectorDivergence G V z)
  swap
  · exact hGauss
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem hA] with y hy
  exact congrArg (fun d : ℝ => chartVolumeDensity G y * d)
    (nullArea_chartDivergence_congr_germ G (hGerm y (hAO hy)).symm)

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualNullAreaPartitionDivergence_graphIntegral
