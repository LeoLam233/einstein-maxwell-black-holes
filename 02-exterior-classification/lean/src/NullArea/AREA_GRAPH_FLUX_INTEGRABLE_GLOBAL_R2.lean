import NULL_AREA_GRAPH_FLUX_COMPACT_INTEGRABLE_R2
import NULL_AREA_ACTUAL_BRANCH_AE_FLUX

open Set Filter Function MeasureTheory
open scoped BigOperators
namespace EMClassification
noncomputable section

/-- The graph flux is globally integrable once it is supported on
the compact base projection of the actual cut-off field. -/
theorem nullArea_graphFlux_integrable_of_compact_support {A : Set SpaceModel}
    (hA : IsCompact A)
    (b ρ : SpaceModel → ℝ) (V : SpaceModel → ℝ × SpaceModel)
    {K : NNReal} (hLip : LipschitzWith K b)
    (hρ : Continuous ρ) (hV : Continuous V)
    (hs : ∀ x ∉ A, V x = 0) :
    Integrable (nullAreaGraphFluxDensity b ρ V) := by
  obtain ⟨Cρ,hr⟩ := hA.exists_bound_of_continuousOn hρ.continuousOn
  obtain ⟨C,hv⟩ := hA.exists_bound_of_continuousOn hV.continuousOn
  have hρ' : ∀ y ∈ A, |ρ y| ≤ max 0 Cρ :=
    fun y hy => (show ‖ρ y‖ ≤ Cρ from hr y hy).trans (le_max_right _ _)
  have hVu : ∀ y ∈ A, |(V y).1| ≤ max 0 C := by
    intro y hy
    rw [← Real.norm_eq_abs]
    exact (norm_fst_le (V y)).trans ((hv y hy).trans (le_max_right _ _))
  have hVi : ∀ y ∈ A, ∀ i : Fin 3, |(V y).2 i| ≤ max 0 C := by
    intro y hy i
    rw [← Real.norm_eq_abs]
    exact (PiLp.norm_apply_le (V y).2 i).trans
      ((norm_snd_le (V y)).trans ((hv y hy).trans (le_max_right _ _)))
  have h := nullArea_graphFlux_compact_integrable hA b ρ V hLip hρ.measurable
    (continuous_fst.comp hV).measurable
    (fun i => ((PiLp.continuous_apply 2 _ i).comp (continuous_snd.comp hV)).measurable)
    (le_max_left _ _) (le_max_left _ _) hρ' hVu hVi
  have hEq : A.indicator (nullAreaGraphFluxDensity b ρ V) = nullAreaGraphFluxDensity b ρ V := by
    funext x
    by_cases hx : x ∈ A
    · exact Set.indicator_of_mem hx _
    · rw [Set.indicator_of_notMem hx,nullAreaGraphFluxDensity,hs x hx]
      simp
  exact hEq ▸ h.integrable_indicator hA.isClosed.measurableSet

end
end EMClassification
#print axioms EMClassification.nullArea_graphFlux_integrable_of_compact_support
