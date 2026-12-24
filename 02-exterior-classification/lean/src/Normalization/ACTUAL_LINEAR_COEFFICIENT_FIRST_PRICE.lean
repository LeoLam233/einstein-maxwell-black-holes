import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-! A finite actual first-order expression such as the native
Hodge operator applied to dT has a value and a derivative price.
The coefficient rate and the field rate are deliberately different. -/
namespace EMClassification
open Set Filter Function
open scoped BigOperators Topology
noncomputable section
set_option maxRecDepth 4200
set_option maxHeartbeats 2050000

theorem norm_actual_finite_linear_expression_first_price
    {E I : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype I]
    (K F : I→E→ℝ) (p u:E) (C C₁ W W₁:ℝ)
    (C0:0≤C) (C10:0≤C₁)
    (a:∀i,DifferentiableAt ℝ (K i) p) (b:∀i,DifferentiableAt ℝ (F i) p)
    (ka:∀i,|K i p|≤C) (kb:∀i,|fderiv ℝ (K i) p u|≤C₁)
    (fa:∀i,|F i p|≤W) (fb:∀i,|fderiv ℝ (F i) p u|≤W₁) :
    let H := fun y=>∑i,K i y*F i y
    DifferentiableAt ℝ H p ∧ |H p|≤(Fintype.card I:ℝ)*(C*W) ∧
      |fderiv ℝ H p u|≤(Fintype.card I:ℝ)*(C₁*W+C*W₁) := by
  classical
  intro H
  let P := fun i:I=>fun y:E=>K i y*F i y
  have R (i:I) (_:i∈Finset.univ) : DifferentiableAt ℝ (P i) p := (a i).mul (b i)
  have FR : DifferentiableAt ℝ H p := DifferentiableAt.fun_sum R
  have S (g:I→ℝ) (U:ℝ) (V:∀i,|g i|≤U) : |∑i,g i|≤(Fintype.card I:ℝ)*U := by
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    calc
      ∑i,|g i|≤∑_i:I,U := Finset.sum_le_sum (fun i _=>V i)
      _=(Fintype.card I:ℝ)*U := by simp
  have value (i:I) : |P i p|≤C*W := by
    rw [show P i p=K i p*F i p by rfl,abs_mul]
    exact mul_le_mul (ka i) (fa i) (abs_nonneg _) C0
  have d (i:I) : fderiv ℝ (P i) p u=
      fderiv ℝ (K i) p u*F i p+K i p*fderiv ℝ (F i) p u := by
    have t := congrArg (fun T:E→L[ℝ]ℝ=>T u) (fderiv_fun_mul (a i) (b i))
    simpa [P,smul_eq_mul,mul_comm,add_comm] using t
  have d₁ (i:I) : |fderiv ℝ (P i) p u|≤C₁*W+C*W₁ := by
    rw [d i]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul]
    exact add_le_add (mul_le_mul (kb i) (fa i) (abs_nonneg _) C10)
      (mul_le_mul (ka i) (fb i) (abs_nonneg _) C0)
  have fd : fderiv ℝ H p u=∑i,fderiv ℝ (P i) p u := by
    have t := congrArg (fun T:E→L[ℝ]ℝ=>T u) (fderiv_fun_sum R)
    simpa only [sum_apply] using t
  refine ⟨FR,S (fun i=>P i p) _ value,?_⟩
  rw [fd]
  exact S _ _ d₁

end
end EMClassification
#print axioms EMClassification.norm_actual_finite_linear_expression_first_price
