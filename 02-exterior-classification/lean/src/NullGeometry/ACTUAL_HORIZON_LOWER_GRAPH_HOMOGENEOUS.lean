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

/-- After the actual distribution vanishes, the original lower
graph satisfies the homogeneous equation for every signed smooth
base test. No smoothness of the lower graph is assumed here. -/
theorem actual_horizon_lower_graph_homogeneous_weak
    (p : M) (z : SpaceTimeModel) (L : SpaceTimeModel ≃L[ℝ] SpaceTimeModel)
    {P : Set M} (hP : MeasurableSet P) {V : Set M} {R : ℝ} (hR : 0 < R)
    (b : SpaceModel → ℝ) (hb₀ : b 0 = 0)
    {C : NNReal} (hLip : LipschitzWith C b) {d₀ d₁ : ℝ} (hBound : ∀ y, b y ∈ Icc d₀ d₁) :
    let e := extChartAt STModel p
    let F := L.toHomeomorph.trans (Homeomorph.addLeft z)
    let X := e.symm ∘ F
    let K := closedBall (0 : SpaceTimeModel) R
    let G := nullFluxBoxMetric (coordTensor H.g p) z L
    (∀ y ∈ K, F y ∈ e.target) →
    (∀ y ∈ K, X y ∈ P ↔ y 0 < b (nullAreaGraphProjection y)) →
    X '' K ⊆ V →
    (∀ φ : M → ℝ, ContMDiff STModel 𝓘(ℝ) ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ V → H.actualNullAreaDistribution P φ = 0) →
    ∃ r > 0, ∀ ψ : SpaceModel → ℝ, ContDiff ℝ ∞ ψ → tsupport ψ ⊆ ball 0 r →
      (∫ x, ∑ i : Fin 3, ((∑ j : Fin 3, horizonPhysicalGraphA G x i (b x) j*
          fderiv ℝ b x (nullAreaWrittenAxis j))+horizonPhysicalGraphC G x i (b x))*
        fderiv ℝ ψ x (nullAreaWrittenAxis i)) = 0 := by
  dsimp only
  intro hMap hSide hV hZero
  let G := nullFluxBoxMetric (coordTensor H.g p) z L
  obtain ⟨χ,hχ,_,_,hχS,r,hr,hχOne⟩ :=
    horizon_pair_graph_common_cutoff b b hLip.continuous.continuousAt
      hLip.continuous.continuousAt hb₀ hb₀ (half_pos hR)
  refine ⟨r,hr,?_⟩
  intro ψ hψ hψS
  let f := fun y => χ y*ψ (nullAreaGraphProjection y)
  have hf : ContDiff ℝ ∞ f := hχ.mul (hψ.comp nullAreaGraphProjection.contDiff)
  have hS : tsupport f ⊆ tsupport χ :=
    closure_minimal (fun y hy => subset_tsupport χ (fun h => hy (by simp [f,h]))) isClosed_closure
  obtain ⟨φ,hφ,hφK,hφV,_,hφRead⟩ := H.actual_horizon_lower_graph_model_test_flux
    p z L hP hR b hLip hBound f hf (hS.trans hχS) hMap hSide hV
  have h := hZero φ hφ hφK hφV
  have hbCut := horizon_full_physical_graph_horizontal_flux G b χ ψ
    (hψ.differentiable (by norm_num)) (fun x hx => (hχOne x (hψS hx)).1)
  rw [hφRead,hbCut] at h
  exact neg_eq_zero.mp h

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.actual_horizon_lower_graph_homogeneous_weak
