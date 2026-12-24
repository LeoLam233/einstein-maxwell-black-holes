import TOD6_HORIZON_UPPER_SUPPORT_TEST_SUPPORT_R2

open Set Filter Function MeasureTheory
open scoped Topology
namespace EMClassification
noncomputable section

/-- Identical graph germs on the projected support give the exact
same complete conormal flux, even though the two global graph
extensions can differ arbitrarily off the test. -/
theorem horizon_full_graph_flux_eq_of_on
    (G : Cov2) (b w : SpaceModel → ℝ) (φ : SpaceTimeModel → ℝ)
    {O : Set SpaceModel} (hO : IsOpen O) (hBW : EqOn b w O)
    (hφ : nullAreaGraphProjection '' tsupport φ ⊆ O) :
    let J := fluxBoxFrame 1 (by norm_num)
    let X := fun (a : SpaceModel → ℝ) y => J (a y,y)
    let F := fun a x => nullAreaGraphFluxDensity a (chartVolumeDensity G ∘ X a)
      (fun y => J.symm (chartGradient G φ (X a y))) x
    (∫ x, F b x) = ∫ x, F w x := by
  dsimp only
  let J := fluxBoxFrame 1 (by norm_num)
  let X := fun (a : SpaceModel → ℝ) y => J (a y,y)
  let F := fun a x => nullAreaGraphFluxDensity a (chartVolumeDensity G ∘ X a)
    (fun y => J.symm (chartGradient G φ (X a y))) x
  have hF (a : SpaceModel → ℝ) :
      (∫ x, F a x) = ∫ x in O, F a x :=
    horizon_full_graph_flux_eq_restrict G a φ hO.measurableSet hφ
  rw [hF b,hF w]
  apply integral_congr_ae
  change ∀ᵐ x ∂((volume : Measure SpaceModel).restrict O), F b x = F w x
  rw [ae_restrict_iff' hO.measurableSet]
  apply Eventually.of_forall
  intro x hx
  have hEq : b =ᶠ[𝓝 x] w := (hO.eventually_mem hx).mono (fun y hy => hBW hy)
  have hValue : X b x = X w x := by dsimp [X]; rw [hBW hx]
  change F b x = F w x
  dsimp only [F]
  rw [nullArea_graphFluxDensity_linear_read,nullArea_graphFluxDensity_linear_read]
  simp only [comp_apply,hValue,hEq.fderiv_eq]

end
end EMClassification
#print axioms EMClassification.horizon_full_graph_flux_eq_of_on