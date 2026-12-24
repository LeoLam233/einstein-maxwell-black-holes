import TOD6_HORIZON_PHYSICAL_GRAPH_COMPARISON_WEAK_R3

open Set Filter Function MeasureTheory
open scoped Topology BigOperators
namespace EMClassification
noncomputable section

theorem horizon_restrict_same_base_flux
    {ι : Type*} [Fintype ι] (μ : Measure SpaceModel)
    (a : SpaceModel → ι → ℝ) (e : ι → SpaceModel) (ψ : SpaceModel → ℝ)
    {O : Set SpaceModel} (hO : MeasurableSet O) (hS : tsupport ψ ⊆ O) :
    (∫ x, ∑ i, a x i * fderiv ℝ ψ x (e i) ∂μ) =
      ∫ x in O, ∑ i, a x i * fderiv ℝ ψ x (e i) ∂μ := by
  let F := fun x => ∑ i, a x i * fderiv ℝ ψ x (e i)
  have hEq : O.indicator F = F := by
    funext x
    by_cases hx : x ∈ O
    · exact indicator_of_mem hx _
    · rw [indicator_of_notMem hx]
      have hE : ψ =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp (fun h => hx (hS h))
      change 0 = F x
      simp only [F,hE.fderiv_eq,Pi.zero_def,fderiv_const_apply,zero_apply,mul_zero,Finset.sum_const_zero]
  change (∫ x, F x ∂μ) = ∫ x in O, F x ∂μ
  rw [← integral_indicator hO,hEq]

end
end EMClassification
#print axioms EMClassification.horizon_restrict_same_base_flux