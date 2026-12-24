import TOD6_HORIZON_MOSER_POWER_TERM_RESTRICT
import TOD6_HORIZON_MOSER_ACTUAL_POWER_ENERGY_R2

open Set Filter Function MeasureTheory
open scoped Topology RealInnerProductSpace
namespace EMClassification
noncomputable section

/-- No equation is imposed outside the physical box: a compact
Lipschitz log test and its genuine derivative already vanish there. -/
theorem horizon_log_vector_test_restrict
    (μ : Measure SpaceModel) (F : SpaceModel → SpaceModel) (B ψ : SpaceModel → ℝ)
    {K : Set SpaceModel} (hK : MeasurableSet K) (hψ : tsupport ψ ⊆ K) :
    let q := fun x => -inner ℝ (F x) (horizonWrittenDualVector (fderiv ℝ ψ x)) - ψ x*B x
    (∫ x, q x ∂μ) = ∫ x in K, q x ∂μ := by
  dsimp only
  apply horizon_integral_eq_restrict_of_vanishes_off μ _ hK
  intro x hx
  have hZ : ψ x = 0 := by
    by_contra h
    exact hx (hψ (subset_tsupport _ h))
  have hD : fderiv ℝ ψ x = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h => hx (hψ ((tsupport_fderiv_subset ℝ) h)))
  simp only [hZ,hD,horizon_written_dual_vector_zero,inner_zero_right,neg_zero,zero_mul,sub_zero]

end
end EMClassification
#print axioms EMClassification.horizon_log_vector_test_restrict