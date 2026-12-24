import TOD6_HORIZON_ACTUAL_GRAPH_DEFINING_TEST_FLUX_R2
import NULL_AREA_CHART_TEST_SUPPORT_R3

open Set Filter Function MeasureTheory Metric
open scoped Topology ContDiff
namespace EMClassification
noncomputable section

theorem horizon_actual_graph_model_flux_germ_congr
    (G : Cov2) (b b' : SpaceModel → ℝ) (f : SpaceTimeModel → ℝ)
    {O : Set SpaceModel} (hEq : EqOn b b' O)
    (hD : ∀ x ∈ O, fderiv ℝ b x = fderiv ℝ b' x)
    (hS : nullAreaGraphProjection '' tsupport f ⊆ O) :
    let J := fluxBoxFrame 1 (by norm_num)
    let X := fun (a : SpaceModel → ℝ) x => J (a x,x)
    let ρ := fun a => chartVolumeDensity G ∘ X a
    let Y := fun a x => J.symm (chartGradient G f (X a x))
    (∫ x, nullAreaGraphFluxDensity b (ρ b) (Y b) x) =
      ∫ x, nullAreaGraphFluxDensity b' (ρ b') (Y b') x := by
  dsimp only
  let J := fluxBoxFrame 1 (by norm_num)
  let X := fun (a : SpaceModel → ℝ) x => J (a x,x)
  apply integral_congr_ae
  apply Eventually.of_forall
  intro x
  by_cases hx : x ∈ O
  · simp only [nullArea_graphFluxDensity_linear_read,Function.comp_apply,hEq hx,hD x hx]
  · have he (a : SpaceModel → ℝ) : chartGradient G f (X a x) = 0 := by
      apply nullArea_chartGradient_zero_of_test_nhds
      apply notMem_tsupport_iff_eventuallyEq.mp
      intro hF
      exact hx (hS ⟨X a x,hF,(nullArea_fluxBoxFrame_one_coords (a x) x).2⟩)
    rw [nullArea_graphFluxDensity_linear_read,nullArea_graphFluxDensity_linear_read]
    change chartVolumeDensity G (X b x) * ((J.symm (chartGradient G f (X b x))).1 -
        fderiv ℝ b x (J.symm (chartGradient G f (X b x))).2) =
      chartVolumeDensity G (X b' x) * ((J.symm (chartGradient G f (X b' x))).1 -
        fderiv ℝ b' x (J.symm (chartGradient G f (X b' x))).2)
    rw [he b,he b',J.symm.map_zero]
    simp

end
end EMClassification
#print axioms EMClassification.horizon_actual_graph_model_flux_germ_congr
