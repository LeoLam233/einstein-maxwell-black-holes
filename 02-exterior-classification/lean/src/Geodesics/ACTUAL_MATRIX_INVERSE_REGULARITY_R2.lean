import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Analysis.Calculus.ContDiff.Operations

open Set
open scoped BigOperators ContDiff
namespace EMClassification

variable {E I : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Fintype I] [DecidableEq I]

private theorem actualCoefficient_finsetSum {A : Type*} (s : Set E) (T : Finset A)
    (f : A → E → ℝ) (h : ∀ i ∈ T, ContDiffOn ℝ ∞ (f i) s) :
    ContDiffOn ℝ ∞ (fun x => ∑ i ∈ T, f i x) s := by
  classical
  induction T using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (contDiffOn_const (c := (0 : ℝ)))
  | @insert a F ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).add
      (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))

private theorem actualCoefficient_finsetProd {A : Type*} (s : Set E) (T : Finset A)
    (f : A → E → ℝ) (h : ∀ i ∈ T, ContDiffOn ℝ ∞ (f i) s) :
    ContDiffOn ℝ ∞ (fun x => ∏ i ∈ T, f i x) s := by
  classical
  induction T using Finset.induction_on with
  | empty => simpa only [Finset.prod_empty] using (contDiffOn_const (c := (1 : ℝ)))
  | @insert a F ha ih =>
    simp only [Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).mul
      (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))

/-- The determinant is the actual finite Leibniz polynomial. -/
theorem actualMatrix_det_contDiffOn (s : Set E) (G : E → Matrix I I ℝ)
    (hg : ∀ i j, ContDiffOn ℝ ∞ (fun z => G z i j) s) :
    ContDiffOn ℝ ∞ (fun z => (G z).det) s := by
  classical
  simp_rw [Matrix.det_apply']
  apply actualCoefficient_finsetSum
  intro p _
  refine contDiffOn_const.mul (actualCoefficient_finsetProd s Finset.univ _ ?_)
  intro i _
  exact hg (p i) i

set_option backward.isDefEq.respectTransparency false in
/-- The coefficient of the actual nonsingular inverse is smooth wherever
the original determinant is nonzero. Its adjugate entry is read as the
actual updated-row determinant, not provided as separate smooth data. -/
theorem actualMatrix_inverse_coefficient_contDiffOn
    (s : Set E) (G : E → Matrix I I ℝ)
    (hg : ∀ i j, ContDiffOn ℝ ∞ (fun z => G z i j) s)
    (hne : ∀ z ∈ s, (G z).det ≠ 0) (i j : I) :
    ContDiffOn ℝ ∞ (fun z => ((G z)⁻¹) i j) s := by
  have hd := actualMatrix_det_contDiffOn s G hg
  let L : E → ℝ := fun z => (G z).det⁻¹
  have hi : ContDiffOn ℝ ∞ L s := hd.inv hne
  have hA : ContDiffOn ℝ ∞ (fun z => (G z).adjugate i j) s := by
    simp_rw [Matrix.adjugate_apply]
    apply actualMatrix_det_contDiffOn
    intro a b
    by_cases ha : a = j
    · subst a
      simp only [Matrix.updateRow_self]
      exact contDiffOn_const
    · simpa only [Matrix.updateRow_ne ha] using hg a b
  simp only [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul]
  exact hi.mul hA

end EMClassification

#print axioms EMClassification.actualMatrix_det_contDiffOn
#print axioms EMClassification.actualMatrix_inverse_coefficient_contDiffOn
