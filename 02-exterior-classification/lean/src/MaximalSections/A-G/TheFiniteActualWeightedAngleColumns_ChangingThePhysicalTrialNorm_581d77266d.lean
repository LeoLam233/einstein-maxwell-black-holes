import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.SpecialFunctions.Sqrt

open Finset
open scoped BigOperators
namespace EMClassification.Tod4
noncomputable section
set_option autoImplicit false
variable {E I:Type*}[NormedAddCommGroup E][NormedSpace ℝ E][Fintype I]
variable {L:I→Type*}[∀i,NormedAddCommGroup (L i)][∀i,InnerProductSpace ℝ (L i)]

def c30rTod5FiniteActualAngularHilbertColumns (V:∀i,E→ₗ[ℝ]L i):E→ₗ[ℝ]PiLp 2 L where
  toFun:=fun u=>WithLp.toLp 2 (fun i=>V i u)
  map_add':=by
    intro u v
    apply WithLp.ofLp_injective
    funext i
    exact (V i).map_add _ _
  map_smul':=by
    intro t u
    apply WithLp.ofLp_injective
    funext i
    exact (V i).map_smul t u

/-- The common physical trial norm is kept verbatim. The proof neither
normalizes individual coordinate test functions nor introduces a second
angular measure for the sum of the gradient and drift energy. -/
theorem c30rTod5_the_actual_finite_family_of_weighted_native_columns_has_the_exact_whole_physical_hilbert_energy_and_drift_bound
    (G K:∀i,E→ₗ[ℝ]L i) (C:I→ℝ) (hC:∀i,0≤C i) (hk:∀i u,‖K i u‖≤C i*‖u‖)
    (one:E)(g0:∀i,G i one=0) :
    let D:=Real.sqrt (∑i,C i^2)
    let dg:=c30rTod5FiniteActualAngularHilbertColumns G
    let dk:=c30rTod5FiniteActualAngularHilbertColumns K
    dg one=0 ∧ 0≤D ∧
      (∀u,‖dk u‖≤D*‖u‖) ∧
      (∀u v,inner ℝ (dg u+dk u) (dg v)=∑i,inner ℝ (G i u+K i u) (G i v)) ∧
      (∀i u,‖G i u‖^2≤‖dg u‖^2) := by
  classical
  intro D dg dk
  have sum0:0≤∑i,C i^2:=Finset.sum_nonneg fun _ _=>sq_nonneg _
  have ds:D^2=∑i,C i^2:=Real.sq_sqrt sum0
  have pair(u v:E):inner ℝ (dg u+dk u) (dg v)=∑i,inner ℝ (G i u+K i u) (G i v):=by
    rw [PiLp.inner_apply]
    rfl
  have eqK(u:E):‖dk u‖^2=∑i,‖K i u‖^2 := by
    rw [←real_inner_self_eq_norm_sq,PiLp.inner_apply]
    exact Finset.sum_congr rfl (fun i _=>real_inner_self_eq_norm_sq _)
  have eqG(u:E):‖dg u‖^2=∑i,‖G i u‖^2 := by
    rw [←real_inner_self_eq_norm_sq,PiLp.inner_apply]
    exact Finset.sum_congr rfl (fun i _=>real_inner_self_eq_norm_sq _)
  have bound(u:E):‖dk u‖^2≤(D*‖u‖)^2:=by
    rw [eqK,mul_pow,ds,Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i _
    rw [←mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hk i u) 2
  have dp:0≤D:=Real.sqrt_nonneg _
  refine ⟨?_,dp,fun u=>le_of_sq_le_sq (bound u) (mul_nonneg dp (norm_nonneg _)),pair,?_⟩
  · apply WithLp.ofLp_injective
    funext i
    exact g0 i
  · intro i u
    rw [eqG]
    exact Finset.single_le_sum (fun j _=>sq_nonneg ‖G j u‖) (Finset.mem_univ i)
end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_actual_finite_family_of_weighted_native_columns_has_the_exact_whole_physical_hilbert_energy_and_drift_bound
