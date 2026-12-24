import C30RTod5TheTrueAdjointAngularDriftCanUseSmoothAbsoluteRegularizationWithAUniformPhysicalWeakErrorR6
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp

namespace EMClassification.Tod4
open Set Filter Function Topology
open scoped Topology BigOperators ContDiff
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {V I:Type*}[NormedAddCommGroup V][NormedSpace ℝ V] [Fintype I]

/-- These are the original chart derivatives, and the drift and principal
rows are those of one fixed divergence. Smooth absolute regularization
adds the nonnegative gradient form and only the signed zeroth-order
drift defect. No sign is assumed for the physical drift divergence. -/
theorem c30rTod5_an_actual_angular_divergence_under_scalar_composition_has_its_exact_second_order_energy_and_zeroth_order_drift_error
    (O:Set V)(Oo:IsOpen O)(e:I→V)(a:I→I→V→ℝ)(b:I→V→ℝ)
    (u:V→ℝ)(ud:∀y∈O,DifferentiableAt ℝ u y)
    (x:V)(hx:x∈O)
    (F F₁ F₂:ℝ→ℝ)(fd:∀q,HasDerivAt F (F₁ q) q)(fdd:∀q,HasDerivAt F₁ (F₂ q) q) :
    let D:=fun (i:I) (w:V→ℝ) y=>fderiv ℝ w y (e i)
    let P:=fun (i:I) y=>∑j,a i j y*D j u y
    let L:=fun (w:V→ℝ) =>∑i,D i (fun y=>(∑j,a i j y*D j w y)+b i y*w y) x
    (∀i,DifferentiableAt ℝ (P i) x)→
    (∀i,DifferentiableAt ℝ (b i) x)→
    L (F∘u)=F₁ (u x)*L u+F₂ (u x)*(∑i,D i u x*P i x)+
      (F (u x)-u x*F₁ (u x))*(∑i,D i (b i) x) := by
  classical
  intro D P L ps bs
  have chain(y:V)(hy:y∈O)(f f':ℝ→ℝ)(ff:HasDerivAt f (f' (u y)) (u y)):
      HasFDerivAt (f∘u) (f' (u y) • fderiv ℝ u y) y := by
    have h:HasFDerivAt (f∘u) ((ContinuousLinearMap.toSpanSingleton ℝ (f' (u y))).comp
        (fderiv ℝ u y)) y:=ff.hasFDerivAt.comp y (ud y hy).hasFDerivAt
    have he:((ContinuousLinearMap.toSpanSingleton ℝ (f' (u y))).comp (fderiv ℝ u y))=
        f' (u y) • fderiv ℝ u y := by
      ext z
      simp [ContinuousLinearMap.comp_apply,smul_eq_mul,mul_comm]
    exact he ▸ h
  have hu:= (ud x hx).hasFDerivAt
  have h₀:=chain x hx F F₁ (fd (u x))
  have h₁:=chain x hx F₁ F₂ (fdd (u x))
  have grad(y:V)(hy:y∈O)(j:I):D j (F∘u) y=F₁ (u y)*D j u y:=by
    change fderiv ℝ (F∘u) y (e j)=F₁ (u y)*fderiv ℝ u y (e j)
    rw [(chain y hy F F₁ (fd (u y))).fderiv]
    rfl
  have row(i:I):
      D i (fun y=>(∑j,a i j y*D j (F∘u) y)+b i y*(F∘u) y) x=
        F₁ (u x)*D i (fun y=>P i y+b i y*u y) x+
        F₂ (u x)*D i u x*P i x+(F (u x)-u x*F₁ (u x))*D i (b i) x := by
    let X:=fun y=>(F₁∘u) y*P i y+(b i y)*(F∘u) y
    let Y:=fun y=>(∑j,a i j y*D j (F∘u) y)+b i y*(F∘u) y
    have g:Y=ᶠ[𝓝 x] X:=by
      filter_upwards [Oo.mem_nhds hx] with y yo
      change (∑j,a i j y*D j (F∘u) y)+b i y*(F∘u) y=(F₁∘u) y*P i y+b i y*(F∘u) y
      congr 1
      simp only [P,Function.comp_apply,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [grad y yo j]
      ring
    have hP:HasFDerivAt (P i) (fderiv ℝ (P i) x) x:=(ps i).hasFDerivAt
    have hB:HasFDerivAt (b i) (fderiv ℝ (b i) x) x:=(bs i).hasFDerivAt
    have A₀:=((h₁.mul hP).add (hB.mul h₀))
    have A₁:=hP.add (hB.mul hu)
    change fderiv ℝ Y x (e i)=F₁ (u x)*fderiv ℝ (fun y=>P i y+b i y*u y) x (e i)+
        F₂ (u x)*fderiv ℝ u x (e i)*P i x+(F (u x)-u x*F₁ (u x))*fderiv ℝ (b i) x (e i)
    rw [g.fderiv_eq]
    have take₀:fderiv ℝ X x=_:=A₀.fderiv
    have take₁:fderiv ℝ (fun y=>P i y+b i y*u y) x=_:=A₁.fderiv
    rw [take₀,take₁]
    simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul,Function.comp_apply]
    ring
  change (∑i,D i (fun y=>(∑j,a i j y*D j (F∘u) y)+b i y*(F∘u) y) x)=
    F₁ (u x)*(∑i,D i (fun y=>P i y+b i y*u y) x)+F₂ (u x)*(∑i,D i u x*P i x)+
      (F (u x)-u x*F₁ (u x))*(∑i,D i (b i) x)
  simp only [Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [row]
  ring

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_an_actual_angular_divergence_under_scalar_composition_has_its_exact_second_order_energy_and_zeroth_order_drift_error