import TOD6_PHYSICAL_AFFINE_GRAPH_GAUSS_R2
import NULL_AREA_ACTUAL_GRAPH_BOX_OPEN_R3

open Set Filter Function MeasureTheory
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section

variable {M : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [MeasurableSpace M] [BorelSpace M]

/-- The base carrying the true tested graph flux is Borel and
lies inside the original physical graph box. It is not necessary
to extend the actual spacetime chart map continuously outside its
true target. -/
theorem nullArea_physical_graphBase_support (p : M) (z₀ : SpaceTimeModel)
    (L : SpaceTimeModel ≃L[ℝ] SpaceTimeModel) (G : Cov2)
    {A : Set (ℝ × SpaceModel)} (hA : IsOpen A) {W : Set M} (hW : MeasurableSet W)
    {b : SpaceModel → ℝ} (hb : Continuous b)
    (V₀ : SpaceTimeModel → SpaceTimeModel)
    (hBox : let e := extChartAt STModel p
      let F := L.toHomeomorph.trans (Homeomorph.addLeft z₀)
      let J := fluxBoxFrame 1 (by norm_num)
      let Φ := e.symm ∘ F ∘ J
      W ⊆ Φ '' A ∧ MapsTo (F ∘ J) A e.target ∧
      (∀ z, V₀ z ≠ 0 → e.symm (F z) ∈ W)) :
    let e := extChartAt STModel p
    let F := L.toHomeomorph.trans (Homeomorph.addLeft z₀)
    let J := fluxBoxFrame 1 (by norm_num)
    let Φ := e.symm ∘ F ∘ J
    let Xb := fun y : SpaceModel => J (b y,y)
    let V := (F ⁻¹' e.target).indicator V₀
    let B := {y | (b y,y) ∈ A ∧ Φ (b y,y) ∈ W}
    MeasurableSet B ∧
      support (nullAreaGraphFluxDensity b (chartVolumeDensity G ∘ Xb)
        (fun y => J.symm (V (Xb y)))) ⊆ B := by
  classical
  let e := extChartAt STModel p
  let F := L.toHomeomorph.trans (Homeomorph.addLeft z₀)
  let J := fluxBoxFrame 1 (by norm_num)
  let Φ := e.symm ∘ F ∘ J
  let Λ := fun y : SpaceModel => (b y,y)
  let Xb := fun y : SpaceModel => J (Λ y)
  let V := (F ⁻¹' e.target).indicator V₀
  let B := {y | Λ y ∈ A ∧ Φ (Λ y) ∈ W}
  let U := Λ ⁻¹' A
  obtain ⟨hIm,hMap,hV⟩ := hBox
  have hΛ : Continuous Λ := hb.prodMk continuous_id
  have hU : IsOpen U := hA.preimage hΛ
  have hΦ : ContinuousOn Φ A := (continuousOn_extChartAt_symm p).comp
    (F.continuous.comp J.continuous).continuousOn hMap
  let f : U → M := fun y => Φ (Λ y.val)
  have hf : Continuous f := continuousOn_iff_continuous_domRestrict.mp
    (hΦ.comp hΛ.continuousOn (fun _ h => h))
  have hEq : B = (Subtype.val : U → SpaceModel) '' (f ⁻¹' W) := by
    ext y
    constructor
    · intro hy
      exact ⟨⟨y,hy.1⟩,hy.2,rfl⟩
    · rintro ⟨q,hq,rfl⟩
      exact ⟨q.property,hq⟩
  change MeasurableSet B ∧ _
  refine ⟨?_,?_⟩
  · rw [hEq]
    exact (MeasurableEmbedding.subtype_coe hU.measurableSet).measurableSet_image'
      (hW.preimage hf.measurable)
  · intro y hy
    have hNz : V (Xb y) ≠ 0 := by
      intro hv
      apply hy
      change nullAreaGraphFluxDensity b (chartVolumeDensity G ∘ Xb)
        (fun y => J.symm (V (Xb y))) y = 0
      simp [nullAreaGraphFluxDensity,hv]
    have hReg : Xb y ∈ F ⁻¹' e.target := by
      by_contra hn
      exact hNz (indicator_of_notMem hn _)
    have hNz' : V₀ (Xb y) ≠ 0 := by
      intro hn
      exact hNz ((indicator_of_mem hReg V₀).trans hn)
    have hyW : Φ (Λ y) ∈ W := hV _ hNz'
    obtain ⟨q,hq,heq⟩ := hIm hyW
    have hQ : e.symm (F (J q)) = e.symm (F (J (Λ y))) := heq
    have hR : F (J (Λ y)) ∈ e.target := hReg
    have hF := congrArg e hQ
    change e (e.symm (F (J q))) = e (e.symm (F (J (Λ y)))) at hF
    have hL : F (J q) ∈ e.target := hMap hq
    rw [e.right_inv hL,e.right_inv hR] at hF
    have hEq' : q = Λ y := J.injective (F.injective hF)
    have hm : Λ y ∈ A := hEq' ▸ hq
    exact ⟨hm,hyW⟩

end
end EMClassification
#print axioms EMClassification.nullArea_physical_graphBase_support
