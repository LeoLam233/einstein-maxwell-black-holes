import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.Deriv.Mul
open Set Function Filter
open scoped Topology ContDiff
namespace EMClassification.C30RSeatEnds
noncomputable section
local notation "Y" => (ℝ×ℝ)
local notation "T" => (ℝ×Y)
local notation "B" => (Y→L[ℝ]Y→L[ℝ]ℝ)

/-- On a true overlap of a moving chart and its receiver, differentiate the
actual transported metric. The derivative of both angular columns is
obtained from the velocity ODE itself, not a separately supplied Jacobi law. -/
theorem the_true_two_angular_columns_of_a_smooth_chart_flow_have_zero_metric_time_derivative_when_their_own_native_velocity_satisfies_the_Killing_equation
 (φ:T→Y)(v:Y→Y)(g:Y→B)(p:T)(a b:Y)
 (φc:ContDiffAt ℝ 2 φ p)(vc:DifferentiableAt ℝ v (φ p))(gc:DifferentiableAt ℝ g (φ p))
 (ode:(fun q:T=>fderiv ℝ φ q ((1:ℝ),(0:Y)))=ᶠ[𝓝 p] v ∘ φ)
 (kill:∀u w:Y,(fderiv ℝ g (φ p) (v (φ p))) u w +
   g (φ p) (fderiv ℝ v (φ p) u) w+g (φ p) u (fderiv ℝ v (φ p) w)=0):
 HasDerivAt (fun t:ℝ=>g (φ (t,p.2)) (fderiv ℝ φ (t,p.2) (0,a)) (fderiv ℝ φ (t,p.2) (0,b))) 0 p.1:=by
 let J:=fderiv ℝ φ p
 let dJ:=fderiv ℝ (fderiv ℝ φ) p
 have d1:HasFDerivAt φ J p:=(φc.differentiableAt (by norm_num)).hasFDerivAt
 have d2:HasFDerivAt (fderiv ℝ φ) dJ p:=by
   have S:ContDiffAt ℝ 1 (fderiv ℝ φ) p:=φc.fderiv_right (by norm_num [minSmoothness])
   exact (S.differentiableAt (by norm_num)).hasFDerivAt
 let ev: (T→L[ℝ]Y)→L[ℝ]Y:=ContinuousLinearMap.apply ℝ Y ((1:ℝ),(0:Y))
 have eq:HasFDerivAt (v ∘ φ) (ev.comp dJ) p:=
   (ev.hasFDerivAt.comp p d2).congr_of_eventuallyEq ode.symm
 have df:HasFDerivAt (v ∘ φ) ((fderiv ℝ v (φ p)).comp J) p:=vc.hasFDerivAt.comp p d1
 have mixed(u:Y):dJ (1,0) (0,u)=fderiv ℝ v (φ p) (J (0,u)):=by
   refine ((φc.isSymmSndFDerivAt (by norm_num [minSmoothness])).eq ((1:ℝ),(0:Y)) ((0:ℝ),u)).trans ?_
   exact congrArg (fun L:T→L[ℝ]Y=>L (0,u)) (eq.unique df)
 have pt:HasDerivAt (fun t:ℝ=>(t,p.2)) ((1:ℝ),(0:Y)) p.1:=
   (hasDerivAt_id' p.1).prodMk (hasDerivAt_const p.1 p.2)
 have dh:HasDerivAt (fun t:ℝ=>φ (t,p.2)) (J (1,0)) p.1:=d1.comp_hasDerivAt_of_eq p.1 pt rfl
 have j0:J (1,0)=v (φ p):=ode.self_of_nhds
 rw [j0] at dh
 have dbase:HasDerivAt (fun t:ℝ=>g (φ (t,p.2))) (fderiv ℝ g (φ p) (v (φ p))) p.1:=
   by
     have outer:HasFDerivAt g (fderiv ℝ g (φ p)) (φ p):=gc.hasFDerivAt
     have h:=HasFDerivAt.comp_hasDerivAt_of_eq (l:=g) (l':=fderiv ℝ g (φ p)) (f:=fun t:ℝ=>φ (t,p.2)) (f':=v (φ p)) p.1 outer dh (show φ p=φ (p.1,p.2) from rfl)
     exact h
 have dj:HasDerivAt (fun t:ℝ=>fderiv ℝ φ (t,p.2)) (dJ (1,0)) p.1:=d2.comp_hasDerivAt_of_eq p.1 pt rfl
 have col(u:Y):HasDerivAt (fun t:ℝ=>fderiv ℝ φ (t,p.2) (0,u)) (fderiv ℝ v (φ p) (J (0,u))) p.1:=by
   rw [←mixed u]
   simpa only [map_zero,add_zero] using dj.clm_apply (hasDerivAt_const p.1 ((0:ℝ),u))
 have H:=(dbase.clm_apply (col a)).clm_apply (col b)
 convert! H using 1
 simpa only [J,_root_.add_apply] using (kill (J (0,a)) (J (0,b))).symm
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_true_two_angular_columns_of_a_smooth_chart_flow_have_zero_metric_time_derivative_when_their_own_native_velocity_satisfies_the_Killing_equation
