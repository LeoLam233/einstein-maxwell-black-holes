import TOD6_HORIZON_ACTUAL_GRAPHCOS_JOINT_C1_R2

open Set Filter Function Metric
open scoped Topology
namespace EMClassification
noncomputable section

theorem horizon_finite_family_uniform_bound_on_compact
    {ι X : Type*} [Fintype ι] [TopologicalSpace X] (f : ι → X → ℝ)
    {K : Set X} (hK : IsCompact K) (hf : ∀ i, ContinuousOn (f i) K) :
    ∃ B ≥ 0, ∀ i, ∀ x ∈ K, |f i x| ≤ B := by
  classical
  choose B hB using fun i => hK.exists_bound_of_continuousOn (hf i)
  refine ⟨∑ i : ι, max (B i) 0,Finset.sum_nonneg (fun _ _ => le_max_right _ _),?_⟩
  intro i x hx
  have hBi := hB i x hx
  rw [Real.norm_eq_abs] at hBi
  exact hBi.trans ((le_max_left _ _).trans (Finset.single_le_sum
    (f := fun j : ι => max (B j) 0) (fun j _ => le_max_right (B j) 0) (Finset.mem_univ i)))

end
end EMClassification
#print axioms EMClassification.horizon_finite_family_uniform_bound_on_compact
