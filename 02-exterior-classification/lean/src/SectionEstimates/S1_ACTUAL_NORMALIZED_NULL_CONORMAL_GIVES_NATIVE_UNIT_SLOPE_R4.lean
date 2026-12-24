import Mathlib.Analysis.InnerProductSpace.LinearMap

open Set Filter Function Metric
open scoped Topology RealInnerProductSpace
namespace EMClassification.Tod4
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The transformed genuine null conormal gives exactly one unit
spatial gradient of its graph in the retained Lorentz normal
clock. No metric normalization of a different spatial chart
goes into the unit conclusion. -/
theorem actualS1_lorentz_clock_normalized_true_null_conormal_has_unit_gradient
    (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
    (B : V→L[ℝ]V→L[ℝ]ℝ) (A : (ℝ × E) ≃L[ℝ] V)
    (N : ∀ x y,B (A x) (A y)= -x.1*y.1+inner ℝ x.2 y.2)
    (w : V) (wn : B w w=0) (k : ℝ) (k0 : 0<k) (d : E→L[ℝ]ℝ)
    (read : ∀ t x,k*(-B w (A (t,x)))=t-d x) :
    ∃ u : E,‖u‖=1 ∧ d=innerSL ℝ u := by
  let v := A.symm w
  have vw : A v=w := A.apply_symm_apply w
  have h := read 1 0
  rw [←vw,N,map_zero,sub_zero,inner_zero_right,mul_one,add_zero,neg_neg] at h
  have p : 0<v.1 := by
    have E : v.1=1/k := (eq_div_iff k0.ne').2 ((mul_comm v.1 k).trans h)
    rw [E]
    exact div_pos one_pos k0
  have q := wn
  rw [←vw,N,real_inner_self_eq_norm_sq] at q
  have norm : ‖v.2‖=v.1 := by
    have E : (‖v.2‖-v.1)*(‖v.2‖+v.1)=0 := by nlinarith only [q]
    exact sub_eq_zero.mp ((mul_eq_zero.mp E).resolve_right (by linarith only [norm_nonneg v.2,p]))
  let u := k • v.2
  refine ⟨u,?_,?_⟩
  · unfold u
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos k0,norm,h]
  · apply ContinuousLinearMap.ext
    intro x
    have W := read 0 x
    rw [←vw,N,mul_zero,zero_add,zero_sub,mul_neg,neg_inj] at W
    change d x=inner ℝ (k • v.2) x
    rw [real_inner_smul_left]
    exact W.symm

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_lorentz_clock_normalized_true_null_conormal_has_unit_gradient

