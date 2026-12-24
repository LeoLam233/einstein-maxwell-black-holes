import TOD4_GRAPH_ACTUAL_FILLING_DENSE_CORE_COMPACTNESS_R2

/-! Simultaneous physical chart approximation by finite ranges.
The reconstructed scalar is the same global height and the mesh
ranges are combined once, independently of the chosen height. -/
namespace EMClassification.Tod4
open Set Filter Function TopologicalSpace
open scoped Topology BigOperators
noncomputable section

theorem actualFilling_finite_rank_from_same_partition
    {I ι L : Type*} [Fintype ι] [NormedAddCommGroup L] [NormedSpace ℝ L]
    {Y : ι→Type*} [∀ i,NormedAddCommGroup (Y i)] [∀ i,NormedSpace ℝ (Y i)]
    (R : ∀ i,Y i→L[ℝ] L) (u : I→L) (v : ∀ i,I→Y i)
    (same : ∀ w,∑ i,R i (v i w)=u w)
    (loc : ∀ i,∀ δ>0,∃ K : Submodule ℝ (Y i),∃ _ : FiniteDimensional ℝ K,
       ∀ w,∃ a : K,‖v i w-(a:Y i)‖≤δ) :
    ∀ ε>0,∃ M : Submodule ℝ L,∃ _ : FiniteDimensional ℝ M,
      ∀ w,∃ b : M,‖u w-(b:L)‖≤ε := by
  classical
  intro ε ε₀
  let C := ∑ i,‖R i‖
  have C₀ : 0≤C := Finset.sum_nonneg (fun _ _=>norm_nonneg _)
  let δ := ε/(C+1)
  have d₀ : 0<δ := div_pos ε₀ (by positivity)
  choose K kF k using fun i=>loc i δ d₀
  let _ : ∀ i,FiniteDimensional ℝ (K i) := kF
  let J : (∀ i,K i)→ₗ[ℝ] L := ∑ i,(R i).toLinearMap.comp
    ((K i).subtype.comp (LinearMap.proj i))
  let M := J.range
  have Mfin : FiniteDimensional ℝ M := inferInstance
  refine ⟨M,Mfin,?_⟩
  intro w
  choose a ha using fun i=>k i w
  have JR : J a=∑ i,R i (a i) := by simp [J,LinearMap.sum_apply]
  refine ⟨⟨J a,⟨a,rfl⟩⟩,?_⟩
  change ‖u w-J a‖≤ε
  rw [←same w,JR,←Finset.sum_sub_distrib]
  simp_rw [←map_sub]
  calc
    _ ≤ ∑ i,‖R i (v i w-a i)‖ := norm_sum_le _ _
    _ ≤ ∑ i,‖R i‖*δ := Finset.sum_le_sum (fun i _=>(((R i).le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (ha i) (norm_nonneg _))))
    _ = C*δ := by
      exact (Finset.sum_mul _ _ _).symm
    _ ≤ ε := by
      dsimp only [δ]
      rw [←mul_div_assoc]
      apply (div_le_iff₀ (show 0<C+1 by positivity)).mpr
      nlinarith only [ε₀]

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualFilling_finite_rank_from_same_partition