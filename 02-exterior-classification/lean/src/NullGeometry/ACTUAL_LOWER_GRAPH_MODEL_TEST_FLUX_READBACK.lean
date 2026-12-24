import TOD6_HORIZON_AFFINE_LIFT_GRADIENT_EQ_R2
import TOD6_ACTUAL_DISTRIBUTION_AFFINE_GRAPH_FLUX_R2
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

open Set Filter Function MeasureTheory Metric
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

/-- Transfer the actual past-set distribution to the exact graph flux
of a model test, by one support-controlled physical lift and a larger
cutoff that is already one near that test. -/
theorem actual_horizon_lower_graph_model_test_flux_readback
    (p : M) (z : SpaceTimeModel) (L : SpaceTimeModel ≃L[ℝ] SpaceTimeModel)
    {P : Set M} (hP : MeasurableSet P)
    {V : Set M} {R : ℝ} (hR : 0 < R)
    (b : SpaceModel → ℝ) {C : NNReal} (hb : LipschitzWith C b)
    {d₀ d₁ : ℝ} (hB : ∀ y, b y ∈ Icc d₀ d₁)
    (f : SpaceTimeModel → ℝ) (hf : ContDiff ℝ ∞ f)
    (hfK : tsupport f ⊆ closedBall 0 (R/2)) :
    let e := extChartAt STModel p
    let F := L.toHomeomorph.trans (Homeomorph.addLeft z)
    let X := e.symm ∘ F
    let K := closedBall (0 : SpaceTimeModel) R
    let G := nullFluxBoxMetric (coordTensor H.g p) z L
    let J := fluxBoxFrame 1 (by norm_num)
    let Xb := fun y : SpaceModel => J (b y,y)
    (∀ y ∈ K, F y ∈ e.target) →
    (∀ y ∈ K, X y ∈ P ↔ y 0 < b (nullAreaGraphProjection y)) →
    X '' K ⊆ V →
    ∃ φ : M → ℝ, ContMDiff STModel 𝓘(ℝ) ∞ φ ∧ HasCompactSupport φ ∧
      tsupport φ ⊆ V ∧ tsupport φ ⊆ e.source ∧
      (∀ y, F y ∈ e.target → φ (X y) = f y) ∧ ((∀ y, 0 ≤ f y) → ∀ x, 0 ≤ φ x) ∧
      H.actualNullAreaDistribution P φ =
        ∫ y, nullAreaGraphFluxDensity b (chartVolumeDensity G ∘ Xb)
          (fun y => J.symm (chartGradient G f (Xb y))) y := by
  dsimp only
  intro hMap hSide hV
  let e := extChartAt STModel p
  let F := L.toHomeomorph.trans (Homeomorph.addLeft z)
  let X := e.symm ∘ F
  let K := closedBall (0 : SpaceTimeModel) R
  let K₁ := closedBall (0 : SpaceTimeModel) (R/2)
  let G := nullFluxBoxMetric (coordTensor H.g p) z L
  let J := fluxBoxFrame 1 (by norm_num)
  let Xb := fun y : SpaceModel => J (b y,y)
  let B : ContDiffBump (0 : SpaceTimeModel) := ⟨3*R/4,R,by linarith,by linarith⟩
  have hKK : K₁ ⊆ K := closedBall_subset_closedBall (by linarith)
  obtain ⟨φ,hφ,hφK,hφs,hφR⟩ := H.actual_horizon_affine_test_lift p z L f hf
    (isCompact_closedBall _ _) hfK (fun y hy => hMap y (hKK hy))
  have hBs : tsupport (B : SpaceTimeModel → ℝ) ⊆ K := by rw [B.tsupport_eq]
  obtain ⟨w,hw,hwK,hws,hwR⟩ := H.actual_horizon_affine_test_lift p z L B B.contDiff
    (isCompact_closedBall _ _) hBs hMap
  have hInv (y : SpaceTimeModel) (hy : y ∈ K) : F.symm (e (X y)) = y := by
    change F.symm (e (e.symm (F y))) = y
    rw [e.right_inv (hMap y hy),F.symm_apply_apply]
  have hSrc : tsupport w ⊆ e.source := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := hws hx
    exact e.map_target (hMap y hy)
  have hOne : ∀ x ∈ tsupport φ, w =ᶠ[𝓝 x] fun _ => (1:ℝ) := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := hφs hx
    let a := fun x : M => F.symm (e x)
    have hyK := hKK hy
    have hXS : X y ∈ e.source := e.map_target (hMap y hyK)
    have hC : ContinuousAt a (X y) := F.symm.continuous.continuousAt.comp
      ((continuousOn_extChartAt p).continuousAt ((isOpen_extChartAt_source p).mem_nhds hXS))
    have hY : a (X y) = y := hInv y hyK
    have hI : y ∈ ball (0 : SpaceTimeModel) (3*R/4) := by
      rw [mem_ball]
      exact (show dist y 0 ≤ R/2 from hy).trans_lt (by linarith)
    filter_upwards [(isOpen_extChartAt_source p).eventually_mem hXS,
      hC.tendsto.eventually ((hY.symm ▸ isOpen_ball.mem_nhds hI))] with x hxS hxI
    have hT : F (a x) ∈ e.target := by
      change F (F.symm (e x)) ∈ e.target
      rw [F.apply_symm_apply]
      exact e.map_source hxS
    have hBack : X (a x) = x := by
      change e.symm (F (F.symm (e x))) = x
      rw [F.apply_symm_apply,e.left_inv hxS]
    rw [← hBack]
    exact (hwR _ hT).trans (B.one_of_mem_closedBall (ball_subset_closedBall hxI))
  have hSide' : ∀ y ∈ F.symm '' (e '' tsupport w),
      X y ∈ P ↔ y 0 < b (nullAreaGraphProjection y) := by
    rintro y ⟨_,⟨x,hx,rfl⟩,rfl⟩
    obtain ⟨y,hy,rfl⟩ := hws hx
    change X (F.symm (e (X y))) ∈ P ↔ (F.symm (e (X y))) 0 < b (nullAreaGraphProjection (F.symm (e (X y))))
    rw [hInv y hy]
    exact hSide y hy
  refine ⟨φ,hφ,hφK,(hφs.trans ((image_mono hKK).trans hV)),?_,hφR,?_,?_⟩
  · intro x hx
    obtain ⟨y,hy,rfl⟩ := hφs hx
    exact e.map_target (hMap y (hKK hy))
  · intro hNonneg x
    by_cases hx : x ∈ tsupport φ
    · obtain ⟨y,hy,rfl⟩ := hφs hx
      rw [hφR y (hMap y (hKK hy))]
      exact hNonneg _
    · have hZ : φ x = 0 := by by_contra h; exact hx (subset_tsupport _ h)
      rw [hZ]
  · have h := H.actualNullAreaDistribution_affine_graph_flux hw hφ hOne hwK p z L hP hSrc hb hB hSide'
    have hGrad := horizon_affine_lift_gradient_eq G p z L f φ (fun y hy => hMap _ (hKK (hfK hy))) hφR
    change H.actualNullAreaDistribution P φ =
      ∫ y, nullAreaGraphFluxDensity b (chartVolumeDensity G ∘ Xb)
        (fun y => J.symm (((F ⁻¹' e.target).indicator (chartGradient G (φ ∘ X))) (Xb y))) y at h
    rw [show (F ⁻¹' e.target).indicator (chartGradient G (φ ∘ X)) = chartGradient G f from hGrad] at h
    exact h

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.actual_horizon_lower_graph_model_test_flux_readback