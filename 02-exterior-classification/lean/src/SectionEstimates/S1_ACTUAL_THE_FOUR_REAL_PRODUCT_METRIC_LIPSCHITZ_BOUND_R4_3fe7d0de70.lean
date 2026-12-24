import TOD4_TOD5_S1_ACTUAL_THE_TRUE_COMPACT_UNIT_PRODUCT_PAYS_THE_FULL_BILINEAR_OPERATOR_NORM_FROM_PHYSICAL_EVALUATIONS_R2
import DOC_ACTUAL_END_METRIC_READ_R3
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.MeanValue

namespace EMClassification.Tod4
open Set Filter Function Topology Metric
open scoped Topology ContDiff BigOperators
noncomputable section

def actualS1NativeFourBasis (i : Ix4) : ℝ×SpaceModel := Fin.cases (1,0) (fun j : Ix3=>(0,endUnitAxis j)) i

def actualS1NativeFourCoefficient (v : ℝ×SpaceModel) (i : Ix4) : ℝ := Fin.cases v.1 (fun j : Ix3=>v.2 j) i

theorem actualS1_the_four_true_product_basis_columns_expand_the_same_vector
    (v : ℝ×SpaceModel) :
    (∑ i : Ix4,actualS1NativeFourCoefficient v i • actualS1NativeFourBasis i)=v := by
  rw [Fin.sum_univ_succ]
  apply Prod.ext
  · change (ContinuousLinearMap.fst ℝ ℝ SpaceModel)
      (actualS1NativeFourCoefficient v 0 • actualS1NativeFourBasis 0+
        ∑ i : Ix3,actualS1NativeFourCoefficient v i.succ • actualS1NativeFourBasis i.succ)=v.1
    simp [actualS1NativeFourCoefficient,actualS1NativeFourBasis,map_add,map_sum,smul_eq_mul]
  · change (ContinuousLinearMap.snd ℝ ℝ SpaceModel)
      (actualS1NativeFourCoefficient v 0 • actualS1NativeFourBasis 0+
        ∑ i : Ix3,actualS1NativeFourCoefficient v i.succ • actualS1NativeFourBasis i.succ)=v.2
    simpa [actualS1NativeFourCoefficient,actualS1NativeFourBasis,map_add,map_sum,map_smul] using
      sum_smul_endUnitAxis v.2

theorem actualS1_each_true_product_coefficient_has_absolute_value_at_most_its_vector_norm
    (v : ℝ×SpaceModel) (i : Ix4) :
    |actualS1NativeFourCoefficient v i|≤‖v‖ := by
  refine Fin.cases ?_ (fun j=>?_) i
  · change |v.1|≤‖v‖
    rw [←Real.norm_eq_abs]
    exact le_max_left _ _
  · change |v.2 j|≤‖v‖
    rw [←Real.norm_eq_abs]
    exact (PiLp.norm_apply_le v.2 j).trans (le_max_right _ _)

set_option maxHeartbeats 4300000 in
/-- Exact evaluation on the actual four product columns
determines the entire bilinear form. The estimate is in the
ordinary bundled two-slot operator norm. -/
theorem actualS1_full_native_bilinear_operator_norm_is_paid_by_the_four_true_product_columns
    (B : (ℝ×SpaceModel)→L[ℝ](ℝ×SpaceModel)→L[ℝ]ℝ)
    (M : ℝ) (M₀ : 0≤M)
    (test : ∀ i j : Ix4,|B (actualS1NativeFourBasis i) (actualS1NativeFourBasis j)|≤M) :
    ‖B‖≤16*M := by
  apply actualS1_real_bilinear_operator_norm_le_of_unit_pair_absolute_price B (16*M) (by positivity)
  intro v w V W
  let e := actualS1NativeFourBasis
  let a := actualS1NativeFourCoefficient v
  let b := actualS1NativeFourCoefficient w
  have E : B v w=∑ i : Ix4,∑ j : Ix4,a i*(b j*B (e i) (e j)) := by
    calc
      B v w=B (∑ i : Ix4,a i•e i) (∑ j : Ix4,b j•e j) := by
        rw [actualS1_the_four_true_product_basis_columns_expand_the_same_vector v,
          actualS1_the_four_true_product_basis_columns_expand_the_same_vector w]
      _ = _ := by
        simp only [map_sum,map_smul,_root_.sum_apply,_root_.smul_apply,smul_eq_mul,Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        ring
  rw [E]
  calc
    _ ≤ ∑ i : Ix4,|∑ j : Ix4,a i*(b j*B (e i) (e j))|:= Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : Ix4,∑ _ : Ix4,M := by
      apply Finset.sum_le_sum
      intro i _
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      apply Finset.sum_le_sum
      intro j _
      have A := (actualS1_each_true_product_coefficient_has_absolute_value_at_most_its_vector_norm v i).trans_eq V
      have B := (actualS1_each_true_product_coefficient_has_absolute_value_at_most_its_vector_norm w j).trans_eq W
      rw [abs_mul,abs_mul]
      calc
        _ ≤ 1*(1*M) := mul_le_mul A (mul_le_mul B (test i j) (abs_nonneg _) zero_le_one)
          (mul_nonneg (abs_nonneg _) (abs_nonneg _)) zero_le_one
        _ = M := by simp
    _ = 16*M := by simp [Fintype.card_fin]; ring

set_option maxHeartbeats 6500000 in
/-- A true native compact convex screen requires only
smoothness of the 16 actual physical entries, not a separate
differentiability proof involving nested operator norms.
Their compact scalar derivative prices give the full metric
Lipschitz bound used to move the future cone. -/
theorem actualS1_smooth_original_four_column_entries_give_a_compact_Lipschitz_bound_in_the_full_true_metric
    (g : (ℝ×SpaceModel)→(ℝ×SpaceModel)→L[ℝ](ℝ×SpaceModel)→L[ℝ]ℝ)
    (U K : Set (ℝ×SpaceModel)) (Uo : IsOpen U) (KC : IsCompact K) (Kv : Convex ℝ K) (KU : K⊆U)
    (G : ∀ i j : Ix4,ContDiffOn ℝ 1 (fun x=>g x (actualS1NativeFourBasis i) (actualS1NativeFourBasis j)) U) :
    ∃ C : NNReal,LipschitzOnWith C g K := by
  classical
  let E := actualS1NativeFourBasis
  let f (i j : Ix4) (x : ℝ×SpaceModel) := g x (E i) (E j)
  have cost (i j : Ix4) : ∃ C≥0,∀ x∈K,∀ y∈K,|f i j x-f i j y|≤C*dist x y := by
    have gs : ContDiffOn ℝ 1 (f i j) U := G i j
    have aC : ContinuousOn (fun q=>‖fderiv ℝ (f i j) q‖) K :=
      ((gs.continuousOn_fderiv_of_isOpen Uo (by norm_num)).norm).mono KU
    obtain ⟨A,B⟩ := KC.bddAbove_image aC
    let C := max A 0
    refine ⟨C,le_max_right _ _,?_⟩
    intro x X y Y
    have q : ‖f i j x-f i j y‖≤C*‖x-y‖ := Convex.norm_image_sub_le_of_norm_fderiv_le
      (fun q Q=>(gs.contDiffAt (Uo.mem_nhds (KU Q))).differentiableAt (by norm_num))
      (fun q Q=>(B ⟨q,Q,rfl⟩).trans (le_max_left A (0:ℝ))) Kv Y X
    rw [←Real.norm_eq_abs,dist_eq_norm]
    exact q
  choose C C₀ h using cost
  let M := ∑ i : Ix4,∑ j : Ix4,C i j
  have M₀ : 0≤M := Finset.sum_nonneg (fun i _=>Finset.sum_nonneg (fun j _=>C₀ i j))
  have Cb (i j : Ix4) : C i j≤M :=
    (Finset.single_le_sum (f:=C i) (fun j _=>C₀ i j) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (f:=fun i=>∑ j : Ix4,C i j)
        (fun i _=>Finset.sum_nonneg (fun j _=>C₀ i j)) (Finset.mem_univ i))
  let L : NNReal := ⟨16*M,by positivity⟩
  refine ⟨L,LipschitzOnWith.of_dist_le_mul ?_⟩
  intro x X y Y
  rw [dist_eq_norm]
  have B := actualS1_full_native_bilinear_operator_norm_is_paid_by_the_four_true_product_columns
    (g x-g y) (M*dist x y) (mul_nonneg M₀ dist_nonneg)
    (fun i j=>by
      change |f i j x-f i j y|≤_
      exact (h i j x X y Y).trans (mul_le_mul_of_nonneg_right (Cb i j) dist_nonneg))
  change ‖g x-g y‖≤(16*M)*dist x y
  simpa only [mul_assoc] using B

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_the_four_true_product_basis_columns_expand_the_same_vector
#print axioms EMClassification.Tod4.actualS1_each_true_product_coefficient_has_absolute_value_at_most_its_vector_norm
#print axioms EMClassification.Tod4.actualS1_full_native_bilinear_operator_norm_is_paid_by_the_four_true_product_columns
#print axioms EMClassification.Tod4.actualS1_smooth_original_four_column_entries_give_a_compact_Lipschitz_bound_in_the_full_true_metric
