import TOD6_ACTUAL_LOWER_GRAPH_MODEL_TEST_FLUX_R2
import TOD6_HORIZON_FULL_HORIZONTAL_PHYSICAL_FLUX_R2

open Set Filter Function MeasureTheory Metric
open scoped Topology ContDiff Manifold BigOperators
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
  [MeasurableSpace M] [BorelSpace M]
namespace ClassificationInput
variable (H : ClassificationInput (M:=M) (S:=S))

/-- The original geometric distribution gives the lower graph
inequality, and its real upper support gives the upper equality, for
the same nonnegative base test. The auxiliary cutoff disappears. -/
theorem actual_horizon_graph_pair_signs
    (p : M) (z : SpaceTimeModel) (L : SpaceTimeModel ≃L[ℝ] SpaceTimeModel)
    {P : Set M} (hP : MeasurableSet P) {V : Set M} {R δ : ℝ} (hR : 0 < R) (hδ : 0 < δ)
    (b w : SpaceModel → ℝ) (hb : ContinuousAt b 0) (hw : ContinuousAt w 0)
    (hb₀ : b 0 = 0) (hw₀ : w 0 = 0)
    {C : NNReal} (hLip : LipschitzWith C b) {d₀ d₁ : ℝ} (hBound : ∀ y, b y ∈ Icc d₀ d₁) :
    let e := extChartAt STModel p
    let F := L.toHomeomorph.trans (Homeomorph.addLeft z)
    let X := e.symm ∘ F
    let K := closedBall (0 : SpaceTimeModel) R
    let G := nullFluxBoxMetric (coordTensor H.g p) z L
    let J := fluxBoxFrame 1 (by norm_num)
    let Xw := fun y : SpaceModel => J (w y,y)
    (∀ y ∈ K, F y ∈ e.target) →
    (∀ y ∈ K, X y ∈ P ↔ y 0 < b (nullAreaGraphProjection y)) →
    X '' K ⊆ V →
    (∀ φ : M → ℝ, ContMDiff STModel 𝓘(ℝ) ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ V → (∀ y, 0 ≤ φ y) → 0 ≤ H.actualNullAreaDistribution P φ) →
    (∀ f : SpaceTimeModel → ℝ, ContDiff ℝ (1+1) f →
      nullAreaGraphProjection '' tsupport f ⊆ ball 0 δ →
      (∫ x, nullAreaGraphFluxDensity w (chartVolumeDensity G ∘ Xw)
        (fun y => J.symm (chartGradient G f (Xw y))) x) = 0) →
    ∃ r > 0, ∀ ψ : SpaceModel → ℝ, ContDiff ℝ ∞ ψ →
      (∀ y, 0 ≤ ψ y) → tsupport ψ ⊆ ball 0 r →
      let hFlux := fun (a : SpaceModel → ℝ) x =>
        ∑ i : Fin 3, ((∑ j : Fin 3, horizonPhysicalGraphA G x i (a x) j*
            fderiv ℝ a x (nullAreaWrittenAxis j))+horizonPhysicalGraphC G x i (a x))*
          fderiv ℝ ψ x (nullAreaWrittenAxis i)
      (∫ x, hFlux b x) ≤ 0 ∧ (∫ x, hFlux w x) = 0 := by
  dsimp only
  intro hMap hSide hV hPos hUpper
  let G := nullFluxBoxMetric (coordTensor H.g p) z L
  obtain ⟨χ,hχ,hχK,hχPos,hχS,r,hr,hχOne⟩ :=
    horizon_pair_graph_common_cutoff b w hb hw hb₀ hw₀ (half_pos hR)
  let r' := min r δ
  refine ⟨r',lt_min hr hδ,?_⟩
  intro ψ hψ hψPos hψS
  let f := fun y => χ y*ψ (nullAreaGraphProjection y)
  obtain ⟨hf,_,hfPos,hfχ,hfπ⟩ :=
    horizon_cut_base_test_props χ ψ hχ hψ hχK hχPos hψPos
  have hfK : tsupport f ⊆ closedBall 0 (R/2) := hfχ.trans hχS
  obtain ⟨φ,hφ,hφK,hφV,hφPos,hφRead⟩ := H.actual_horizon_lower_graph_model_test_flux
    p z L hP hR b hLip hBound f hf hfK hMap hSide hV
  have hφNonneg := hPos φ hφ hφK hφV (hφPos hfPos)
  have hUpper₀ := hUpper f (hf.of_le (by norm_num))
    (hfπ.trans (hψS.trans (ball_subset_ball (min_le_right r δ))))
  have hdψ := hψ.differentiable (by norm_num)
  have hbCut := horizon_full_physical_graph_horizontal_flux G b χ ψ hdψ
    (fun x hx => (hχOne x (ball_subset_ball (min_le_left r δ) (hψS hx))).1)
  have hwCut := horizon_full_physical_graph_horizontal_flux G w χ ψ hdψ
    (fun x hx => (hχOne x (ball_subset_ball (min_le_left r δ) (hψS hx))).2)
  constructor
  · rw [hφRead,hbCut] at hφNonneg
    exact neg_nonneg.mp hφNonneg
  · rw [hwCut] at hUpper₀
    exact neg_eq_zero.mp hUpper₀

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.actual_horizon_graph_pair_signs