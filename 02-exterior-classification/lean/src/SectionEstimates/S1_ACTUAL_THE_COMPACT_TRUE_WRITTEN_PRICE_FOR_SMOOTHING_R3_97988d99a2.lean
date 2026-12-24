import TOD4_TOD5_S1_ACTUAL_THE_TRUE_COMPACT_TRANSVERSE_BASE_PAYS_A_FINITE_SMOOTH_SUBORDINATE_PARTITION_ON_AN_OPEN_BUFFER_R3
import Mathlib.Analysis.Calculus.ContDiff.Bounds

namespace EMClassification.Tod4
open Set Filter Function Topology
open scoped Topology ContDiff BigOperators
noncomputable section

/-- On a compact actual written working region, the finite smooth
partition has one uniform derivative price. It controls every
unit direction in that same chart, so the smoothing accuracy can
be fixed once rather than chosen per graph point. -/
theorem actualS1_one_compact_native_region_pays_a_single_derivative_price_for_all_partition_weights
    {I : Type*} (S : Finset I) (χ : I→SpaceModel→ℝ)
    (K O : Set SpaceModel) (KC : IsCompact K) (Oo : IsOpen O) (KO : K⊆O)
    (smooth : ∀ i∈S,ContDiffOn ℝ ∞ (χ i) O) :
    ∃ L : ℝ,0≤L∧∀ x∈K,∀ v : SpaceModel,
      (∑ i∈S,|fderiv ℝ (χ i) x v|)≤L*‖v‖ := by
  let A (x : SpaceModel) := ∑ i∈S,‖fderiv ℝ (χ i) x‖
  have c (i : I) (hi : i∈S) : ContinuousOn (fun x=>‖fderiv ℝ (χ i) x‖) K :=
    (continuous_norm.comp_continuousOn
      ((smooth i hi).continuousOn_fderiv_of_isOpen Oo (by simp))).mono KO
  have csum (J : Finset I) (JS : J⊆S) :
      ContinuousOn (fun x=>∑ i∈J,‖fderiv ℝ (χ i) x‖) K := by
    classical
    induction J using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty] using (continuous_const.continuousOn :
        ContinuousOn (fun _ : SpaceModel=>(0:ℝ)) K)
    | @insert j J n ih =>
        simp only [Finset.sum_insert n]
        exact (c j (JS (Finset.mem_insert_self _ _))).add
          (ih (fun i I=>JS (Finset.mem_insert_of_mem I)))
  have cA : ContinuousOn A K := csum S (fun _ I=>I)
  obtain ⟨L,B⟩ := KC.bddAbove_image cA
  refine ⟨max L 0,le_max_right _ _,?_⟩
  intro x X v
  have cost : A x≤max L 0 := (B ⟨x,X,rfl⟩).trans (le_max_left _ _)
  calc
    _ ≤ ∑ i∈S,‖fderiv ℝ (χ i) x‖*‖v‖ := by
      apply Finset.sum_le_sum
      intro i _
      rw [←Real.norm_eq_abs]
      exact (fderiv ℝ (χ i) x).le_opNorm v
    _=A x*‖v‖ := by unfold A; rw [Finset.sum_mul]
    _≤max L 0*‖v‖ := mul_le_mul_of_nonneg_right cost (norm_nonneg _)

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_one_compact_native_region_pays_a_single_derivative_price_for_all_partition_weights
