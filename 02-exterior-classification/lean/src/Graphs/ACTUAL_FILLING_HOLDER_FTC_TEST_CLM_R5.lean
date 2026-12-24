import TOD4_GRAPH_ACTUAL_HOLDER_COMPOSE_STRICT_R13
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! Continuous linear tests for the genuine large Hölder spaces.
Closedness is from the exact evaluation/FTC identities, not from
closing smooth functions in the full C^α norm. Thus an arbitrary
C^{0,α} forcing remains in the eventual range of the inverse. -/
namespace EMClassification.Tod4
open Set Filter Function ContinuousLinearMap TopologicalSpace MeasureTheory
open scoped Topology BoundedContinuousFunction NNReal
noncomputable section
variable {X : Type*} [MetricSpace X]

def actualFillingHolderEvalCLM (α : ℝ) (x : X) :
    actualGraphHolderSubmodule X α→L[ℝ]ℝ :=
  ((BoundedContinuousFunction.evalCLM (𝕜:=ℝ) x).comp
    (ContinuousLinearMap.fst ℝ (X→ᵇℝ) (ActualGraphHolderPairs X→ᵇℝ))).comp
    (actualGraphHolderSubmodule X α).subtypeL

theorem actualFillingHolderEvalCLM_actual_read (α : ℝ) (x : X)
    (u : actualGraphHolderSubmodule X α) :
    actualFillingHolderEvalCLM α x u=u.val.1 x := rfl

def actualFillingHolderFTCIntegral (α : ℝ) (γ : ℝ→X) (hγ : Continuous γ) (a b : ℝ) :
    actualGraphHolderSubmodule X α→L[ℝ]ℝ := by
  let J : actualGraphHolderSubmodule X α→ₗ[ℝ]ℝ :=
    { toFun := fun u=>∫ t in a..b,u.val.1 (γ t)
      map_add' := fun u v=>by
        change (∫ t in a..b,(u.val.1 (γ t)+v.val.1 (γ t)))=_
        exact intervalIntegral.integral_add ((u.val.1.continuous.comp hγ).intervalIntegrable a b)
          ((v.val.1.continuous.comp hγ).intervalIntegrable a b)
      map_smul' := fun r u=>by
        change (∫ t in a..b,r*u.val.1 (γ t))=r*(∫ t in a..b,u.val.1 (γ t))
        exact intervalIntegral.integral_const_mul r _ }
  have B (u : actualGraphHolderSubmodule X α) : ‖J u‖ ≤ |b-a| * ‖u‖ := by
    change ‖(∫ t in a..b,u.val.1 (γ t))‖ ≤ |b-a| * ‖u‖
    have C (t : ℝ) (_ : t∈uIoc a b) : ‖u.val.1 (γ t)‖≤‖u‖ := by
      rw [Real.norm_eq_abs]
      exact actualGraphHolder_carries_same_value_bound α u (γ t)
    simpa only [mul_comm] using intervalIntegral.norm_integral_le_of_norm_le_const C
  let M : ℝ≥0 := ⟨|b-a|,abs_nonneg _⟩
  have L : LipschitzWith M J := LipschitzWith.of_dist_le_mul (fun u v=>by
    have D : dist u v=‖u-v‖ := by
      change dist (u.val : ActualGraphHolderPairAmbient X) v.val=‖u.val-v.val‖
      exact dist_eq_norm _ _
    rw [dist_eq_norm,D]
    have E : J (u-v)=J u-J v := J.map_sub u v
    calc
      _ = ‖J (u-v)‖ := congrArg (norm : ℝ→ℝ) E.symm
      _ ≤ _ := B (u-v))
  exact ⟨J,L.continuous⟩

theorem actualFillingHolderFTCIntegral_actual_read (α : ℝ) (γ : ℝ→X) (hγ : Continuous γ)
    (a b : ℝ) (u : actualGraphHolderSubmodule X α) :
    actualFillingHolderFTCIntegral α γ hγ a b u=∫ t in a..b,u.val.1 (γ t) := rfl

variable {E I : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def actualFillingHolderTestKernel (T : I→E→L[ℝ]ℝ) : Submodule ℝ E where
  carrier := {x |∀ i,T i x=0}
  zero_mem' := fun i=>(T i).map_zero
  add_mem' := fun hx hy i=>by rw [(T i).map_add,hx i,hy i,add_zero]
  smul_mem' := fun r x hx i=>by rw [(T i).map_smul,hx i,smul_zero]

theorem actualFillingHolder_test_kernel_closed (T : I→E→L[ℝ]ℝ) :
    IsClosed (actualFillingHolderTestKernel T : Set E) := by
  have L : (actualFillingHolderTestKernel T : Set E)=(⋂ i,{x | T i x=0}) := by
    ext x
    rw [Set.mem_iInter]
    rfl
  rw [L]
  exact isClosed_iInter (fun i=>isClosed_eq (T i).continuous continuous_const)

instance [CompleteSpace E] (T : I→E→L[ℝ]ℝ) : CompleteSpace (actualFillingHolderTestKernel T) :=
  (actualFillingHolder_test_kernel_closed T).completeSpace_coe

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualFillingHolderEvalCLM_actual_read
#print axioms EMClassification.Tod4.actualFillingHolderFTCIntegral_actual_read
#print axioms EMClassification.Tod4.actualFillingHolder_test_kernel_closed
