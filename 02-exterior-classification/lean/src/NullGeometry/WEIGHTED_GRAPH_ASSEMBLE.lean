import NULL_AREA_GRAPH_FLUX_INTEGRAL_READ_R2
import NULL_AREA_DIVERGENCE_PRODUCT_RULE_R6

open Set Filter Function MeasureTheory
open scoped BigOperators
namespace EMClassification
noncomputable section

/-- Sum the four exact weighted coordinate FTC identities, leaving
only the single physical graph covector contraction. -/
theorem nullArea_weightedGraph_flux_assemble (ρ b : SpaceModel → ℝ)
    (V : SpaceModel → ℝ × SpaceModel) (μ : Measure SpaceModel)
    (ν : Measure SpaceTimeModel) {A : Set SpaceTimeModel}
    (W : Ix4 → SpaceTimeModel → ℝ)
    (hI : ∀ i, IntegrableOn (fun x => fderiv ℝ (W i) x (eAxis i)) A ν)
    (hu : Integrable (fun x => ρ x * (V x).1) μ)
    (hh : ∀ j : Fin 3, Integrable (fun x =>
      ρ x * (fderiv ℝ b x (nullAreaWrittenAxis j) * (V x).2 j)) μ)
    (hV : (∫ z in A, fderiv ℝ (W 0) z (eAxis 0) ∂ν) =
      ∫ x, ρ x * (V x).1 ∂μ)
    (hH : ∀ j : Fin 3, (∫ z in A, fderiv ℝ (W j.succ) z (eAxis j.succ) ∂ν) =
      -(∫ x, ρ x * (fderiv ℝ b x (nullAreaWrittenAxis j) * (V x).2 j) ∂μ)) :
    (∫ z in A, (∑ i : Ix4, fderiv ℝ (W i) z (eAxis i)) ∂ν) =
      ∫ x, nullAreaGraphFluxDensity b ρ V x ∂μ := by
  rw [integral_finsetSum _ (fun i _ => hI i),Fin.sum_univ_succ,hV]
  simp_rw [hH]
  rw [Finset.sum_neg_distrib,← sub_eq_add_neg]
  exact (nullArea_graphFlux_integral_read b ρ V μ hu hh).symm

end
end EMClassification
#print axioms EMClassification.nullArea_weightedGraph_flux_assemble
