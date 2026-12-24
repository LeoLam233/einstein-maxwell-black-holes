import TOD4_GRAPH_ACTUAL_FILLING_NATIVE_HOLDER_POLYNOMIAL_JET_ALGEBRA_R2
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-! The actual ADM parameter acts quadratically on inverse metric
coefficients and their written derivatives. The Hölder factors are
fixed after the physical chart is selected, before heights vary. -/
namespace EMClassification.Tod4
open Set Filter Function TopologicalSpace ContinuousLinearMap
open scoped Topology BigOperators BoundedContinuousFunction
noncomputable section
variable {X E : Type*} [MetricSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]

local instance fillingHolderScalarGroup (α : ℝ) : NormedAddCommGroup (actualGraphHolderSubmodule X α) :=
  (actualGraphHolderSubmodule X α).normedAddCommGroup

local instance fillingHolderScalarSpace (α : ℝ) : NormedSpace ℝ (actualGraphHolderSubmodule X α) :=
  Submodule.normedSpace (actualGraphHolderSubmodule X α)

def actualFillingHolderParameterQuadratic (α : ℝ)
    (A B C : actualGraphHolderSubmodule X α) (z : ℝ×E) : actualGraphHolderSubmodule X α :=
  A+z.1 • B+(z.1)^2 • C

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem actualFilling_Holder_parameter_quadratic_reads_same_coefficients
    (α : ℝ) (A B C : actualGraphHolderSubmodule X α) (z : ℝ×E) (x : X) :
    (actualFillingHolderParameterQuadratic α A B C z).val.1 x=
      A.val.1 x+z.1*B.val.1 x+z.1^2*C.val.1 x := rfl

theorem actualFilling_Holder_parameter_quadratic_is_strict
    (α : ℝ) (A B C : actualGraphHolderSubmodule X α) (z : ℝ×E) :
    ActualFillingHasStrictHolderDerivative α z (actualFillingHolderParameterQuadratic α A B C) := by
  let T := ContinuousLinearMap.fst ℝ ℝ E
  let U := (ContinuousLinearMap.id ℝ ℝ).smulRight B
  let V := (ContinuousLinearMap.id ℝ ℝ).smulRight C
  have t : HasStrictFDerivAt (fun z : ℝ×E=>z.1) T z := T.hasStrictFDerivAt
  have q := t.mul t
  have u := U.hasStrictFDerivAt.comp z t
  have v := V.hasStrictFDerivAt.comp z q
  have h := ((hasStrictFDerivAt_const A z).add u).add v
  refine ⟨0+U.comp T+V.comp (z.1 • T+z.1 • T),?_⟩
  have e : actualFillingHolderParameterQuadratic α A B C=
      ((fun _ : ℝ×E=>A)+(fun x=>U x.1))+(fun x=>V ((((fun z : ℝ×E=>z.1)*(fun z : ℝ×E=>z.1))) x)) := by
    funext x
    dsimp [actualFillingHolderParameterQuadratic,U,V,ContinuousLinearMap.smulRight_apply]
    rw [pow_two]
  rw [e]
  exact h

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualFilling_Holder_parameter_quadratic_reads_same_coefficients
#print axioms EMClassification.Tod4.actualFilling_Holder_parameter_quadratic_is_strict