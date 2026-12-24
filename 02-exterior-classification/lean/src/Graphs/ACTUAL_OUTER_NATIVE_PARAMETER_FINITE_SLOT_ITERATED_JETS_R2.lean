import TOD4_GRAPH_ACTUAL_OUTER_NATIVE_PRESSURE_ALL_ORDER_COMPACT_CHAIN_R4
import Mathlib.Analysis.Calculus.ContDiff.Basic

open Set Filter Function Matrix Metric
open scoped Topology Matrix ContDiff BigOperators
namespace EMClassification.Tod4
noncomputable section

/-- The true derivative of a finite family is paid by the actual
coordinate derivative bounds, in the native sup product norm. -/
theorem actualOuter_uniform_native_finite_slot_jet_budget
    {E I : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype I]
    (f : E→I→ℝ) (x : E) (k : ℕ) (B : ℝ) (B0 : 0≤B)
    (reg : ∀ i,ContDiffAt ℝ ∞ (fun y=>f y i) x)
    (price : ∀ i,‖iteratedFDeriv ℝ k (fun y=>f y i) x‖≤B) :
    ‖iteratedFDeriv ℝ k f x‖≤B := by
  have R : ContDiffAt ℝ ∞ f x := contDiffAt_pi.2 reg
  apply ContinuousMultilinearMap.opNorm_le_bound B0
  intro v
  have nb : 0≤B*∏ i : Fin k,‖v i‖ := by positivity
  apply (pi_norm_le_iff_of_nonneg nb).2
  intro i
  let L : (I→ℝ)→L[ℝ]ℝ := ContinuousLinearMap.proj i
  have F := L.iteratedFDeriv_comp_left R (i:=k) (by simp)
  have h := congrArg (fun Z : E[×k]→L[ℝ]ℝ=>Z v) F
  change iteratedFDeriv ℝ k (fun y=>f y i) x v=iteratedFDeriv ℝ k f x v i at h
  rw [←h]
  exact ((iteratedFDeriv ℝ k (fun y=>f y i) x).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right (price i) (by positivity))

theorem actualOuter_uniform_native_pair_jet_budget
    {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (f : E→F) (g : E→G) (x : E) (k : ℕ) (B : ℝ)
    (F : ContDiffAt ℝ ∞ f x) (G : ContDiffAt ℝ ∞ g x)
    (A : ‖iteratedFDeriv ℝ k f x‖≤B) (D : ‖iteratedFDeriv ℝ k g x‖≤B) :
    ‖iteratedFDeriv ℝ k (fun y=>(f y,g y)) x‖≤B := by
  rw [iteratedFDeriv_prodMk F G (i:=k) (by simp),ContinuousMultilinearMap.opNorm_prod]
  exact max_le A D

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualOuter_uniform_native_finite_slot_jet_budget
#print axioms EMClassification.Tod4.actualOuter_uniform_native_pair_jet_budget
