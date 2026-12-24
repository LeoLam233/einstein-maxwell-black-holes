import TOD4_GRAPH_ACTUAL_FILLING_HOLDER_STRICT_LOCAL_RESIDUAL_R4

/-! The finite true graph jets enter the same Hölder algebra
as bounded linear slot reads and frozen chart coefficients.
Finite polynomial operations keep the actual values and
strict Fréchet derivatives without losing a Hölder order. -/
namespace EMClassification.Tod4
open Set Filter Function TopologicalSpace ContinuousLinearMap
open scoped Topology BigOperators BoundedContinuousFunction
noncomputable section
variable {I X E : Type*} [MetricSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]

local instance localHGroup (α : ℝ) : NormedAddCommGroup (actualGraphHolderSubmodule X α) :=
  (actualGraphHolderSubmodule X α).normedAddCommGroup

local instance localHSpace (α : ℝ) : NormedSpace ℝ (actualGraphHolderSubmodule X α) :=
  Submodule.normedSpace (actualGraphHolderSubmodule X α)

inductive ActualFillingHolderPoly (I X : Type*) [MetricSpace X] (α : ℝ) where
  | atom : I→ActualFillingHolderPoly I X α
  | constant : actualGraphHolderSubmodule X α→ActualFillingHolderPoly I X α
  | add : ActualFillingHolderPoly I X α→ActualFillingHolderPoly I X α→ActualFillingHolderPoly I X α
  | neg : ActualFillingHolderPoly I X α→ActualFillingHolderPoly I X α
  | mul : ActualFillingHolderPoly I X α→ActualFillingHolderPoly I X α→ActualFillingHolderPoly I X α

def ActualFillingHolderPoly.eval (α : ℝ)
    (p : ActualFillingHolderPoly I X α) (a : I→actualGraphHolderSubmodule X α) :
    actualGraphHolderSubmodule X α :=
  match p with
  | .atom j => a j
  | .constant c => c
  | .add u v => u.eval α a+v.eval α a
  | .neg u => -u.eval α a
  | .mul u v => actualGraphHolderPairMul α (u.eval α a) (v.eval α a)

def ActualFillingHolderPoly.read (α : ℝ)
    (p : ActualFillingHolderPoly I X α) (a : I→ℝ) (x : X) : ℝ :=
  match p with
  | .atom j => a j
  | .constant c => c.val.1 x
  | .add u v => u.read α a x+v.read α a x
  | .neg u => -u.read α a x
  | .mul u v => u.read α a x*v.read α a x

theorem ActualFillingHolderPoly.eval_same_value
    (α : ℝ) (p : ActualFillingHolderPoly I X α) (a : I→actualGraphHolderSubmodule X α) (x : X) :
    (p.eval α a).val.1 x=p.read α (fun j=>(a j).val.1 x) x := by
  induction p with
  | atom j => rfl
  | constant c => rfl
  | add u v U V =>
    change (u.eval α a).val.1 x+(v.eval α a).val.1 x=_
    rw [U,V]
    rfl
  | neg u U =>
    change -(u.eval α a).val.1 x=_
    rw [U]
    rfl
  | mul u v U V =>
    change (actualGraphHolderPairMul α (u.eval α a) (v.eval α a)).val.1 x=_
    rw [actualGraphHolderPairMul_reads_same_value,U,V]
    rfl

theorem ActualFillingHolderPoly.eval_has_same_strict_derivative
    (α : ℝ) (p : ActualFillingHolderPoly I X α)
    (a : I→E→actualGraphHolderSubmodule X α) (w : E)
    (H : ∀ j,ActualFillingHasStrictHolderDerivative α w (a j)) :
    ActualFillingHasStrictHolderDerivative α w (fun v=>p.eval α (fun j=>a j v)) := by
  induction p with
  | atom j => exact H j
  | constant c => exact ⟨0,hasStrictFDerivAt_const c w⟩
  | add u v U V => exact actualFilling_strict_holder_sum_two α w _ _ U V
  | neg u U =>
    obtain ⟨L,R⟩ := U
    exact ⟨-L,R.neg⟩
  | mul u v U V => exact actualFilling_strict_holder_product α w _ _ U V

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.ActualFillingHolderPoly.eval_same_value
#print axioms EMClassification.Tod4.ActualFillingHolderPoly.eval_has_same_strict_derivative
