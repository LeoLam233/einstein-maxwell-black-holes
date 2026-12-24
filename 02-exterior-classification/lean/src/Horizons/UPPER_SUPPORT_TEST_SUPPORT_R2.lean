import TOD6_HORIZON_NULL_UPPER_GRAPH_TEST_FLUX_ZERO_R2
import NULL_AREA_CHART_TEST_SUPPORT_R3
import NULL_AREA_ACTUAL_BEAM_BOX_HIT_COORDS

open Set Filter Function MeasureTheory
open scoped Topology
namespace EMClassification
noncomputable section

/-- A compact test whose base projection lies inside the inner
parameter image vanishes at a genuine generator endpoint outside that
inner rectangle. This uses injection of the same graph projection. -/
theorem horizon_support_test_endpoint_zero
    (P : SpaceModel → SpaceTimeModel) (φ : SpaceTimeModel → ℝ)
    {I O : Set SpaceModel} (hIO : I ⊆ O)
    (hI : InjOn (nullAreaGraphProjection ∘ P) O)
    (hφ : nullAreaGraphProjection '' tsupport φ ⊆ (nullAreaGraphProjection ∘ P) '' I)
    {x : SpaceModel} (hx : x ∈ O) (hxi : x ∉ I) :
    φ (P x) = 0 := by
  by_contra h
  obtain ⟨y,hy,hEq⟩ := hφ ⟨P x,subset_tsupport _ h,rfl⟩
  have he : y = x := hI (hIO hy) hx hEq
  exact hxi (he ▸ hy)

/-- A graph flux from the same compact φ has no support outside the
horizontal projection of its physical support. Consequently the full
base integral agrees with the localized change-of-variables integral. -/
theorem horizon_full_graph_flux_eq_restrict
    (G : Cov2) (f : SpaceModel → ℝ) (φ : SpaceTimeModel → ℝ)
    {I : Set SpaceModel} (hI : MeasurableSet I)
    (hφ : nullAreaGraphProjection '' tsupport φ ⊆ I) :
    let J := fluxBoxFrame 1 (by norm_num)
    let X := fun y : SpaceModel => J (f y,y)
    let V := fun y => J.symm (chartGradient G φ (X y))
    let flux := nullAreaGraphFluxDensity f (chartVolumeDensity G ∘ X) V
    (∫ x, flux x) = ∫ x in I, flux x := by
  dsimp only
  let J := fluxBoxFrame 1 (by norm_num)
  let X := fun y : SpaceModel => J (f y,y)
  let V := fun y => J.symm (chartGradient G φ (X y))
  let flux := nullAreaGraphFluxDensity f (chartVolumeDensity G ∘ X) V
  have hOff (x : SpaceModel) (hx : x ∉ I) : flux x = 0 := by
    have hX : X x ∉ tsupport φ := fun h =>
      hx (hφ ⟨X x,h,(nullArea_fluxBoxFrame_one_coords (f x) x).2⟩)
    have hGrad : chartGradient G φ (X x) = 0 := by
      by_contra h
      exact hX ((nullArea_chartTest_support G φ).1 h)
    have hV : V x = 0 := by simp only [V,hGrad,map_zero]
    rw [show flux x = nullAreaGraphFluxDensity f (chartVolumeDensity G ∘ X) V x from rfl,
      nullArea_graphFluxDensity_linear_read]
    rw [hV]
    simp
  have hEq : I.indicator flux = flux := by
    funext x
    by_cases hx : x ∈ I
    · exact indicator_of_mem hx _
    · rw [indicator_of_notMem hx,hOff x hx]
  change (∫ x, flux x) = ∫ x in I, flux x
  rw [← integral_indicator hI,hEq]

end
end EMClassification
#print axioms EMClassification.horizon_support_test_endpoint_zero
#print axioms EMClassification.horizon_full_graph_flux_eq_restrict