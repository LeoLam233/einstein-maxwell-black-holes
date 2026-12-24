import TOD6_HORIZON_GENERATOR_ACTUAL_FRAME_GLOBAL_GEOMETRIC_TRANSPORT
import TOD6_HORIZON_GENERATOR_ACTUAL_FRAME_ALL_REAL_SCALAR_CONSTRAINTS_R2
import TOD6_HORIZON_GENERATOR_ACTUAL_FRAME_PHYSICAL_PAIR_SCALAR

open Set Filter Function
open scoped Topology Manifold
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

/-- The actual generator carries two all-real screen vectors.
Perpendicularity and orthonormality are preserved as physical
scalars across all chart changes. -/
theorem ClassificationInput.original_horizon_frame_orthonormal_all_real
    (H : ClassificationInput (M:=M) (S:=S)) (β : ℝ → M) (hβ : Continuous β)
    (L : (x : M) → TVec x) (lam : (x : M) → TVec x →L[ℝ] ℝ)
    (κ P : ℝ → ℝ) (hP : ∀ t, HasDerivAt P (κ t) t)
    (hOne : ∀ t, lam (β t) (L (β t)) = 1)
    (hNull : ∀ t, H.g (β t) (L (β t)) (L (β t)) = 0)
    (hX : ∀ j t, β t ∈ (extChartAt STModel j).source →
      HasDerivAt ((extChartAt STModel j) ∘ β) (chartForward j (β t) (L (β t))) t)
    (hRad : ∀ j t, β t ∈ (extChartAt STModel j).source →
      ∃ d : SpaceTimeModel,
        HasDerivAt (fun s => chartForward j (β s) (L (β s))) d t ∧
        d + chartGamma (coordTensor H.g j) (extChartAt STModel j (β t))
          (chartForward j (β t) (L (β t))) (chartForward j (β t) (L (β t))) =
          κ t • chartForward j (β t) (L (β t)))
    (hAux : ∀ j t, β t ∈ (extChartAt STModel j).source →
      DifferentiableAt ℝ (horizonFrameWrittenCovector lam j) (extChartAt STModel j (β t)))
    (hA : ∀ j, ContinuousOn (H.originalHorizonFrameOperator β L lam j)
      (β ⁻¹' (extChartAt STModel j).source))
    (e : Fin 2 → SpaceTimeModel)
    (he₁ : ∀ i, lam (β 0) (e i) = 0)
    (he₂ : ∀ i, H.g (β 0) (L (β 0)) (e i) = 0)
    (he₃ : ∀ i j, H.g (β 0) (e i) (e j) = if i=j then 1 else 0) :
    ∃ E : Fin 2 → ℝ → SpaceTimeModel, (∀ i, E i 0 = e i) ∧
      (∀ i t j, β t ∈ (extChartAt STModel j).source →
        HasDerivAt (fun s => chartForward j (β s) (E i s))
          (H.originalHorizonFrameOperator β L lam j t (chartForward j (β t) (E i t))) t) ∧
      (∀ i t, lam (β t) (E i t) = 0 ∧ H.g (β t) (L (β t)) (E i t) = 0) ∧
      ∀ i j t, H.g (β t) (E i t) (E j t) = if i=j then 1 else 0 := by
  choose E hE0 hE using fun i =>
    H.original_horizon_frame_global_geometric_transport β hβ L lam (e i) hOne hX hAux hA
  have hSlot (i : Fin 2) (j : M) (t : ℝ) (hj : β t ∈ (extChartAt STModel j).source) :
      ∃ ρ : ℝ, H.originalHorizonFrameOperator β L lam j t (chartForward j (β t) (E i t)) +
        chartGamma (coordTensor H.g j) (extChartAt STModel j (β t))
          (chartForward j (β t) (L (β t))) (chartForward j (β t) (E i t)) =
        ρ • chartForward j (β t) (L (β t)) := by
    let x := extChartAt STModel j (β t)
    let v := chartForward j (β t) (L (β t))
    let u := chartForward j (β t) (E i t)
    let Q := horizonFrameWrittenCovector lam j
    let G := coordTensor H.g j
    refine ⟨-(horizonGeneratorCovectorDerivative G Q x v u),?_⟩
    change horizonGeneratorFrameLinear G (horizonFrameWrittenGenerator L j) Q x u +
      chartGamma G x v u = _
    rw [horizon_generator_frame_linear_reads]
    unfold horizonGeneratorFrameVelocity
    rw [show horizonFrameWrittenGenerator L j x = v from
      horizon_frame_written_generator_physical_read L j (β t) hj,sub_add_cancel]
  have hL (i : Fin 2) : ∀ t, lam (β t) (E i t) = 0 := by
    intro t
    rw [← he₁ i,← hE0 i]
    refine horizon_frame_all_real_scalar_from_local_jet (fun s => lam (β s) (E i s)) ?_ t
    intro s
    have hs : β s ∈ (extChartAt STModel (β s)).source := mem_extChartAt_source (β s)
    exact H.original_horizon_frame_constraint_scalar_jet β hβ L lam (E i) s (β s) hs
      (hAux _ s hs) (hOne s) (hX _ s hs) (hE i s _ hs)
  have hPerp (i : Fin 2) : ∀ t, H.g (β t) (L (β t)) (E i t) = 0 := by
    apply horizon_frame_all_real_perp_from_local_jet _ κ P hP
    · intro t
      have hSrc : β t ∈ (extChartAt STModel (β t)).source := mem_extChartAt_source (β t)
      obtain ⟨dL,hL,hR⟩ := hRad _ t hSrc
      obtain ⟨ρ,hρ⟩ := hSlot i _ t hSrc
      exact H.original_horizon_chartfree_frame_perp_scalar β hβ (fun s => L (β s)) (E i)
        (β t) t (κ t) ρ hSrc (hX _ t hSrc) (hNull t) dL _ hL (hE i t _ hSrc) hR hρ
    · rw [hE0 i]
      exact he₂ i
  refine ⟨E,hE0,hE,fun i t => ⟨hL i t,hPerp i t⟩,?_⟩
  intro i j t
  rw [← he₃ i j,← hE0 i,← hE0 j]
  refine horizon_frame_all_real_scalar_from_local_jet (fun s => H.g (β s) (E i s) (E j s)) ?_ t
  intro s
  have hSrc : β s ∈ (extChartAt STModel (β s)).source := mem_extChartAt_source (β s)
  obtain ⟨ρ,hρ⟩ := hSlot i _ s hSrc
  obtain ⟨σ,hσ⟩ := hSlot j _ s hSrc
  exact H.original_horizon_chartfree_frame_pair_scalar β hβ (fun t => L (β t)) (E i) (E j)
    (β s) s ρ σ hSrc (hX _ s hSrc) (hPerp i s) (hPerp j s) _ _
    (hE i s _ hSrc) (hE j s _ hSrc) hρ hσ

end
end EMClassification
#print axioms EMClassification.ClassificationInput.original_horizon_frame_orthonormal_all_real