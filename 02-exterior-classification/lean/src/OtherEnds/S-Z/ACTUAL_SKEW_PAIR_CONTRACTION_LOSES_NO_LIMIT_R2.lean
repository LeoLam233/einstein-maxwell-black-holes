import TOD6_OTHER_END_ACTUAL_SAME_NATIVE_AF_PAIR_LIMIT_R2
open Set Filter Function
open scoped Topology Matrix BigOperators
namespace EMClassification.Tod4
noncomputable section

/-- Both small physical eigen-contractions pass to the common limit,
on the actual sum of the two limiting null columns. No frame needs
to be chosen along the sequence. -/
theorem other_end_actual_small_contractions_pass_to_same_sum_at_limit
    {X : Type*} (l : Filter X) [NeBot l]
    (F : X → Matrix Ix4 Ix4 ℝ) (k m : X → Ix4 → ℝ)
    (Fstar : Matrix Ix4 Ix4 ℝ) (u v : Ix4 → ℝ)
    (hF : ∀ i j, Tendsto (fun x => F x i j) l (𝓝 (Fstar i j)))
    (hK : ∀ i, Tendsto (fun x => k x i) l (𝓝 (u i)))
    (hM : ∀ i, Tendsto (fun x => m x i) l (𝓝 (v i)))
    (ha : ∀ j, Tendsto (fun x => ∑ i, k x i * F x i j) l (𝓝 0))
    (hb : ∀ j, Tendsto (fun x => ∑ i, m x i * F x i j) l (𝓝 0)) :
    ∀ j, ∑ i, (u i+v i)*Fstar i j = 0 := by
  intro j
  have h₁ : Tendsto (fun x => ∑ i, k x i * F x i j) l (𝓝 (∑ i, u i * Fstar i j)) :=
    tendsto_finsetSum _ (fun i _ => (hK i).mul (hF i j))
  have h₂ : Tendsto (fun x => ∑ i, m x i * F x i j) l (𝓝 (∑ i, v i * Fstar i j)) :=
    tendsto_finsetSum _ (fun i _ => (hM i).mul (hF i j))
  simp only [add_mul,Finset.sum_add_distrib,tendsto_nhds_unique h₁ (ha j),
    tendsto_nhds_unique h₂ (hb j),add_zero]

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.other_end_actual_small_contractions_pass_to_same_sum_at_limit
