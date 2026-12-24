import TOD6_ACTUAL_PARTITION_DIVERGENCE_EQ_WAVE_R2
import NULL_AREA_ACTUAL_DISTRIBUTION_STATIONARY

open Set Filter Function MeasureTheory
open scoped Topology ContDiff Manifold
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
  [MeasurableSpace M] [BorelSpace M]
namespace ClassificationInput
variable (H : ClassificationInput (M:=M) (S:=S))

/-- The original (not truncated) null-area distribution is exactly
the physical graph conormal flux in any graph chart of its actual
past set. The temporary partition cutoff disappears from the flux. -/
theorem actualNullAreaDistribution_affine_graph_flux
    {w φ : M → ℝ} (hw : ContMDiff STModel 𝓘(ℝ) ∞ w)
    (hφ : ContMDiff STModel 𝓘(ℝ) ∞ φ)
    (hOne : ∀ x ∈ tsupport φ, w =ᶠ[𝓝 x] fun _ => (1:ℝ))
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
    let V := (F ⁻¹' e.target).indicator (chartGradient G (φ ∘ X))
    H.actualNullAreaDistribution P φ =
      ∫ y, nullAreaGraphFluxDensity b (chartVolumeDensity G ∘ Xb) (fun y => J.symm (V (Xb y))) y := by
  dsimp only
  let e := extChartAt STModel p
  let F := L.toHomeomorph.trans (Homeomorph.addLeft z₀)
  let X := e.symm ∘ F
  let G := nullFluxBoxMetric (coordTensor H.g p) z₀ L
  let J := fluxBoxFrame 1 (by norm_num)
  let Xb := fun y : SpaceModel => J (b y,y)
  let O := F ⁻¹' e.target
  have hV : O.indicator (fun y => w (X y) • chartGradient G (φ ∘ X) y) =
      O.indicator (chartGradient G (φ ∘ X)) := by
    classical
    funext y
    by_cases hy : y ∈ O
    · rw [indicator_of_mem hy,indicator_of_mem hy]
      by_cases hp : X y ∈ tsupport φ
      · rw [show w (X y) = 1 from (hOne (X y) hp).self_of_nhds,one_smul]
      · have hC : ContinuousAt e.symm (F y) :=
          (continuousOn_extChartAt_symm p).continuousAt ((isOpen_extChartAt_target p).mem_nhds hy)
        have hX : ContinuousAt X y := hC.comp F.continuous.continuousAt
        have hZero : φ ∘ X =ᶠ[𝓝 y] (0 : SpaceTimeModel → ℝ) :=
          hX.eventually (notMem_tsupport_iff_eventuallyEq.mp hp)
        rw [nullArea_chartGradient_zero_of_test_nhds (G:=G) hZero,smul_zero]
    · rw [indicator_of_notMem hy,indicator_of_notMem hy]
  have h := H.actualNullAreaPartitionDivergence_graphIntegral hw hφ hK p z₀ L hP hSrc hb hB hSide
  change (∫ x in P, H.actualNullAreaPartitionDivergence w φ x ∂H.actualLorentzVolume) =
    ∫ y, nullAreaGraphFluxDensity b (chartVolumeDensity G ∘ Xb)
      (fun y => J.symm ((O.indicator (fun y => w (X y) • chartGradient G (φ ∘ X) y)) (Xb y))) y at h
  rw [H.actualNullAreaPartitionDivergence_eq_wave hOne,hV] at h
  exact h

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualNullAreaDistribution_affine_graph_flux