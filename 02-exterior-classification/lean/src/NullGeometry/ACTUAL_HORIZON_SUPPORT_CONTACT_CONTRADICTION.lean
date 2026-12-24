import TOD6_HORIZON_PHYSICAL_TEST_WRITE_SMOOTH_READ
import TOD6_ACTUAL_LOWER_GRAPH_MODEL_TEST_FLUX_READBACK
import TOD6_HORIZON_MATCHED_GRAPH_FLUX_GERM_R3
import TOD6_ACTUAL_DISTRIBUTION_SUPPORT_R2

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

/-- The contradiction at an original distribution support point:
if the two actual graphs agree near the point, the upper graph's
zero flux annihilates every sufficiently local physical test. -/
theorem actual_horizon_support_contradiction_of_graph_contact
    (p : M) (z : SpaceTimeModel) (L : SpaceTimeModel ≃L[ℝ] SpaceTimeModel)
    {P V T : Set M} (hP : MeasurableSet P) (hT : IsOpen T) (hpT : p ∈ T)
    (hTV : T ⊆ V) (hp : p ∈ H.actualNullAreaSupport P V)
    {R δ : ℝ} (hR : 0 < R)
    (b w : SpaceModel → ℝ) {C : NNReal} (hLip : LipschitzWith C b)
    {d₀ d₁ : ℝ} (hB : ∀ y, b y ∈ Icc d₀ d₁)
    {U : Set SpaceModel} (hU : IsOpen U) (hContact : EqOn b w U) :
    let e := extChartAt STModel p
    let F := L.toHomeomorph.trans (Homeomorph.addLeft z)
    let X := e.symm ∘ F
    let K := closedBall (0 : SpaceTimeModel) R
    let K₁ := closedBall (0 : SpaceTimeModel) (R/2)
    let G := nullFluxBoxMetric (coordTensor H.g p) z L
    let J := fluxBoxFrame 1 (by norm_num)
    let Xw := fun y : SpaceModel => J (w y,y)
    (∀ y ∈ K, F y ∈ e.target) →
    (∀ y ∈ K, X y ∈ P ↔ y 0 < b (nullAreaGraphProjection y)) →
    T ⊆ X '' K₁ →
    nullAreaGraphProjection '' K₁ ⊆ U ∩ ball 0 δ →
    (∀ f : SpaceTimeModel → ℝ, ContDiff ℝ (1+1) f →
      nullAreaGraphProjection '' tsupport f ⊆ ball 0 δ →
      (∫ x, nullAreaGraphFluxDensity w (chartVolumeDensity G ∘ Xw)
        (fun y => J.symm (chartGradient G f (Xw y))) x) = 0) →
    False := by
  dsimp only
  intro hMap hSide hTC hProjected hUpper
  let e := extChartAt STModel p
  let F := L.toHomeomorph.trans (Homeomorph.addLeft z)
  let X := e.symm ∘ F
  let K := closedBall (0 : SpaceTimeModel) R
  let K₁ := closedBall (0 : SpaceTimeModel) (R/2)
  let G := nullFluxBoxMetric (coordTensor H.g p) z L
  have hKK : K₁ ⊆ K := closedBall_subset_closedBall (by linarith)
  obtain ⟨φ,hφ,_,hφS,hNz⟩ := H.actualNullAreaSupport_nonzero_test hT hTV hp hpT
  obtain ⟨f,hf,hfK,hφRead,_⟩ := horizon_physical_test_write_smooth_read p z L φ hφ
    (isCompact_closedBall _ _) (fun y hy => hMap _ (hKK hy)) (hφS.trans hTC)
  obtain ⟨φ',_,_,_,hSrc',hφ'Read,_,hFlux⟩ := H.actual_horizon_lower_graph_model_test_flux_readback
    p z L (V:=X '' K) hP hR b hLip hB f hf hfK hMap hSide Subset.rfl
  have hSrc : tsupport φ ⊆ e.source := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := hTC (hφS hx)
    exact e.map_target (hMap y (hKK hy))
  have hEq : φ = φ' := by
    funext x
    by_cases hx : x ∈ e.source
    · let y := F.symm (e x)
      have hF : F y = e x := F.apply_symm_apply _
      have hY : F y ∈ e.target := by rw [hF]; exact e.map_source hx
      have hX : X y = x := by
        change e.symm (F y) = _
        rw [hF,e.left_inv hx]
      rw [← hX]
      exact (hφRead y hY).trans (hφ'Read y hY).symm
    · have hz₁ : φ x = 0 := by by_contra h; exact hx (hSrc (subset_tsupport φ h))
      have hz₂ : φ' x = 0 := by by_contra h; exact hx (hSrc' (subset_tsupport φ' h))
      exact hz₁.trans hz₂.symm
  have hProjection : nullAreaGraphProjection '' tsupport f ⊆ U ∩ ball (0:SpaceModel) δ :=
    (image_mono hfK).trans hProjected
  have hMatch := horizon_full_graph_flux_eq_of_on G b w f hU hContact
    (fun x hx => (hProjection hx).1)
  rw [hEq,hFlux,hMatch,hUpper f (hf.of_le (by norm_num)) (fun x hx => (hProjection hx).2)] at hNz
  exact hNz rfl

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.actual_horizon_support_contradiction_of_graph_contact