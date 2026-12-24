import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.Bochner.Basic

namespace EMClassification.Tod4
open Set Filter MeasureTheory
open scoped Topology ContDiff
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

def c30rTod5AngularAbsRegularization (ε x:ℝ):ℝ:=Real.sqrt (x^2+ε^2)

theorem c30rTod5_positive_angular_regularization_has_its_exact_convex_second_derivative_and_zeroth_order_error
    (ε x:ℝ)(ep:0<ε):
    let F:=c30rTod5AngularAbsRegularization ε
    (HasDerivAt F (x/F x) x) ∧
    HasDerivAt (fun u=>u/F u) (ε^2/(F x)^3) x ∧
    (0≤ε^2/(F x)^3) ∧
    (0≤F x-x*(x/F x) ∧ F x-x*(x/F x)≤ε) ∧
    abs (F x-abs x)≤ε := by
  intro F
  have en:0<ε^2:=sq_pos_of_pos ep
  have X:0<x^2+ε^2:=add_pos_of_nonneg_of_pos (sq_nonneg x) en
  have p:0<F x:=Real.sqrt_pos.2 X
  have s:F x^2=x^2+ε^2:=Real.sq_sqrt X.le
  have hId:HasDerivAt (fun v:ℝ=>v) 1 x:=hasDerivAt_id x
  have hpow:HasDerivAt (fun v:ℝ=>v^2) (2*x) x := by
    simpa using (hasDerivAt_pow 2 x)
  have hConst:HasDerivAt (fun _ : ℝ=>ε^2) 0 x:=hasDerivAt_const x (ε^2)
  have h₀:HasDerivAt (fun v:ℝ=>v^2+ε^2) (2*x) x := by
    have h:=HasDerivAt.add hpow hConst
    have asF:((fun v:ℝ=>v^2)+(fun _ : ℝ=>ε^2))=(fun v:ℝ=>v^2+ε^2):=rfl
    rw [asF,add_zero] at h
    exact h
  have hs:HasDerivAt F ((2*x)/(2*F x)) x:=by
    exact HasDerivAt.sqrt h₀ X.ne'
  have ds:(2*x)/(2*F x)=x/F x:=by field_simp [p.ne']
  have dh:HasDerivAt F (x/F x) x:=ds ▸ hs
  have dquot:HasDerivAt (fun u=>u/F u) ((1*F x-x*(x/F x))/(F x)^2) x :=
    HasDerivAt.div hId dh p.ne'
  have dq: (1*F x-x*(x/F x))/(F x)^2=ε^2/(F x)^3:=by
    field_simp [p.ne']
    nlinarith only [s]
  have qh:HasDerivAt (fun u=>u/F u) (ε^2/(F x)^3) x:=dq ▸ dquot
  have pε:ε≤F x:=le_of_sq_le_sq (by rw [s]; nlinarith only [sq_nonneg x]) p.le
  have err:F x-x*(x/F x)=ε^2/F x:=by
    field_simp [p.ne']
    nlinarith only [s]
  have errLe:ε^2/F x≤ε:=(div_le_iff₀ p).2 (by rw [pow_two];exact mul_le_mul_of_nonneg_left pε ep.le)
  have below:|x|≤F x:=by
    have w:=Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg ε) : x^2≤x^2+ε^2)
    rw [Real.sqrt_sq_eq_abs] at w
    exact w
  have above:F x≤|x|+ε:=le_of_sq_le_sq (by rw [s];nlinarith only [sq_abs x,mul_nonneg (abs_nonneg x) ep.le]) (by positivity)
  refine ⟨dh,qh,div_nonneg en.le (pow_nonneg p.le _),?_,?_⟩
  · rw [err]
    exact ⟨div_nonneg en.le p.le,errLe⟩
  · rw [abs_of_nonneg (sub_nonneg.mpr below)]
    linarith only [above]

/-- Once integration by parts with the convex absolute regularization
has been paid in the same physical measure, its remaining zeroth-order
error is harmless. This passes to the weak absolute-value inequality
using only the literal L¹ test and one uniform pointwise error. -/
theorem c30rTod5_an_original_angular_weak_test_with_convex_regularization_error_passes_to_the_true_absolute_density
    {Y:Type*}[MeasurableSpace Y](μ:Measure Y)(u q:Y→ℝ)(C:ℝ)(Cp:0≤C)
    (qi:Integrable q μ)(ui:Integrable (fun y=>abs (u y)*q y) μ)
    (fi:∀ ε∈Ioo (0:ℝ) 1,Integrable (fun y=>c30rTod5AngularAbsRegularization ε (u y)*q y) μ)
    (weak:∀ ε∈Ioo (0:ℝ) 1,-ε*C≤∫ y,c30rTod5AngularAbsRegularization ε (u y)*q y ∂μ) :
    0≤∫ y,abs (u y)*q y ∂μ := by
  let R:=∫ y,abs (u y)*q y ∂μ
  let Q:=∫ y,abs (q y) ∂μ
  have Qp:0≤Q:=integral_nonneg (fun y=>abs_nonneg (q y))
  by_contra h
  have rn:R<0:=lt_of_not_ge h
  let ε:=min (1/2:ℝ) ((-R)/(2*(Q+C+1)))
  have denominator:0<2*(Q+C+1):=by linarith only [Qp,Cp]
  have ep:0<ε:=lt_min (by norm_num) (div_pos (neg_pos.2 rn) denominator)
  have e₁:ε<1:=(min_le_left _ _).trans_lt (by norm_num)
  have eps:ε∈Ioo (0:ℝ) 1:=⟨ep,e₁⟩
  have sl:ε*(2*(Q+C+1))≤ -R:=(le_div_iff₀ denominator).1 (min_le_right _ _)
  have ae:∀ᵐ y ∂μ,c30rTod5AngularAbsRegularization ε (u y)*q y≤abs (u y)*q y+ε*abs (q y):=by
    refine Filter.Eventually.of_forall ?_
    intro y
    have error:abs (c30rTod5AngularAbsRegularization ε (u y)-abs (u y))≤ε:=
      (c30rTod5_positive_angular_regularization_has_its_exact_convex_second_derivative_and_zeroth_order_error ε (u y) ep).2.2.2.2
    have bound:(c30rTod5AngularAbsRegularization ε (u y)-abs (u y))*q y≤ε*abs (q y):=by
      calc
        _≤abs ((c30rTod5AngularAbsRegularization ε (u y)-abs (u y))*q y):=le_abs_self _
        _=abs (c30rTod5AngularAbsRegularization ε (u y)-abs (u y))*abs (q y):=abs_mul _ _
        _≤_:=mul_le_mul_of_nonneg_right error (abs_nonneg _)
    linarith only [bound]
  have right:Integrable (fun y=>ε*abs (q y)) μ:=qi.abs.const_mul ε
  have mono:=integral_mono_ae (fi ε eps) (ui.add right) ae
  change (∫ y,c30rTod5AngularAbsRegularization ε (u y)*q y ∂μ)≤
    ∫ y,(abs (u y)*q y+ε*abs (q y)) ∂μ at mono
  rw [integral_add ui right,integral_const_mul] at mono
  have bad:0≤R+ε*(Q+C):=by
    have lo:=weak ε eps
    change _≤R+ε*Q at mono
    linarith only [lo,mono]
  nlinarith only [bad,sl,ep,rn]
end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_positive_angular_regularization_has_its_exact_convex_second_derivative_and_zeroth_order_error
#print axioms EMClassification.Tod4.c30rTod5_an_original_angular_weak_test_with_convex_regularization_error_passes_to_the_true_absolute_density
