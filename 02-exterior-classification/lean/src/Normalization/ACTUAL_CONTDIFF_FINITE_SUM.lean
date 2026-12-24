import Mathlib.Analysis.Calculus.ContDiff.Operations

namespace EMClassification
open Set
open scoped ContDiff BigOperators
noncomputable section

theorem norm_actual_contDiffOn_finite_sum
    {E I : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S:Set E) (t:Finset I) (a:I→E→ℝ) (h:∀i∈t,ContDiffOn ℝ ∞ (a i) S) :
    ContDiffOn ℝ ∞ (fun y=>∑i∈t,a i y) S := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (contDiffOn_const (c:=(0:ℝ)))
  | @insert i t hi HT =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add
      (HT (fun j hj=>h j (Finset.mem_insert_of_mem hj)))

end
end EMClassification
#print axioms EMClassification.norm_actual_contDiffOn_finite_sum
