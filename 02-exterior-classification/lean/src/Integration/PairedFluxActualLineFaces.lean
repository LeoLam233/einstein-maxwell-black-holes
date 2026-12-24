import integration_tod3.PairedFluxWeakSwitch
import Mathlib.Analysis.Calculus.ContDiff.Basic

/-! The original switched field has genuine terminal face fluxes.
Taking a constant test in the absolutely continuous interval
identity records the two endpoints without demanding differentiability
on the tie interface. -/
namespace EMClassification.Tod3.SwitchedFlux
open Set Filter MeasureTheory
open scoped Topology ContDiff
noncomputable section

theorem selected_flux_true_interval_faces {A B E : ℝ→ℝ} {a b : ℝ}
    (hA : ContDiff ℝ 1 A) (hB : ContDiff ℝ 1 B) (hE : ContDiff ℝ 1 E) :
    (∫ x in a..b,selectedDerivative A B x*E x+max (A x) (B x)*deriv E x)=
      max (A b) (B b)*E b-max (A a) (B a)*E a := by
  let M := fun x=>max (A x) (B x)
  have Mac : AbsolutelyContinuousOnInterval M a b :=
    maximum_is_AC hA.contDiffOn.absolutelyContinuousOnInterval hB.contDiffOn.absolutelyContinuousOnInterval
  have Pac := Mac.fun_mul (hE.contDiffOn.absolutelyContinuousOnInterval (a:=a) (b:=b))
  have U : AbsolutelyContinuousOnInterval (fun _ : ℝ=>(1:ℝ)) a b :=
    (contDiff_const : ContDiff ℝ 1 (fun _ : ℝ=>(1:ℝ))).contDiffOn.absolutelyContinuousOnInterval
  have P := Pac.integral_mul_deriv_eq_deriv_mul U
  have eq : (∫ x in a..b,deriv (fun y=>M y*E y) x)=
      (∫ x in a..b,selectedDerivative A B x*E x+M x*deriv E x) := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [Mac.ae_differentiableAt] with x hx i
    have d := hx (uIoc_subset_uIcc i)
    have dE := hE.differentiable (by decide) x
    have dm := (d.hasDerivAt.mul dE.hasDerivAt).deriv
    have m := branch_deriv_of_differentiable_max (hA.differentiable (by decide) x)
      (hB.differentiable (by decide) x) d
    change deriv M x=selectedDerivative A B x at m
    change deriv (M*E) x=_
    rw [dm,m]
  simp only [deriv_const,mul_zero,intervalIntegral.integral_zero,mul_one] at P
  rw [eq] at P
  change (∫ x in a..b,selectedDerivative A B x*E x+M x*deriv E x)=M b*E b-M a*E a
  linarith only [P]

theorem selected_flux_plus_smooth_true_interval_faces {A B E J : ℝ→ℝ} {a b : ℝ}
    (hA : ContDiff ℝ 1 A) (hB : ContDiff ℝ 1 B) (hE : ContDiff ℝ 1 E) (hJ : ContDiff ℝ 1 J) :
    (∫ x in a..b,selectedDerivative A B x*E x+max (A x) (B x)*deriv E x+deriv J x)=
      (max (A b) (B b)*E b+J b)-(max (A a) (B a)*E a+J a) := by
  let M := fun x=>max (A x) (B x)
  have Mac : AbsolutelyContinuousOnInterval M a b :=
    maximum_is_AC hA.contDiffOn.absolutelyContinuousOnInterval hB.contDiffOn.absolutelyContinuousOnInterval
  have Pac := Mac.fun_mul (hE.contDiffOn.absolutelyContinuousOnInterval (a:=a) (b:=b))
  have U : AbsolutelyContinuousOnInterval (fun _ : ℝ=>(1:ℝ)) a b :=
    (contDiff_const : ContDiff ℝ 1 (fun _ : ℝ=>(1:ℝ))).contDiffOn.absolutelyContinuousOnInterval
  have P := (Pac.add (hJ.contDiffOn.absolutelyContinuousOnInterval (a:=a) (b:=b))).integral_mul_deriv_eq_deriv_mul U
  have eq : (∫ x in a..b,deriv (fun y=>M y*E y+J y) x)=
      (∫ x in a..b,selectedDerivative A B x*E x+M x*deriv E x+deriv J x) := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [Mac.ae_differentiableAt] with x hx i
    have d := hx (uIoc_subset_uIcc i)
    have dE := hE.differentiable (by decide) x
    have dJ := hJ.differentiable (by decide) x
    have dm := ((d.hasDerivAt.mul dE.hasDerivAt).add dJ.hasDerivAt).deriv
    have m := branch_deriv_of_differentiable_max (hA.differentiable (by decide) x)
      (hB.differentiable (by decide) x) d
    change deriv M x=selectedDerivative A B x at m
    change deriv (M*E+J) x=_
    rw [dm,m]
  simp only [deriv_const,mul_zero,intervalIntegral.integral_zero,mul_one,Pi.add_apply] at P
  have EqP : (∫ x in a..b,deriv ((fun i=>M i*E i)+J) x)=
      (∫ x in a..b,selectedDerivative A B x*E x+M x*deriv E x+deriv J x) := eq
  rw [EqP] at P
  change (∫ x in a..b,selectedDerivative A B x*E x+M x*deriv E x+deriv J x)=
    M b*E b+J b-(M a*E a+J a)
  linarith only [P]

#print axioms selected_flux_true_interval_faces
#print axioms selected_flux_plus_smooth_true_interval_faces
end
end EMClassification.Tod3.SwitchedFlux
