import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! C30R L4775–4792. The true maximum of the two smooth flux coefficients
has precisely the selected weak derivative. At tie the differentiable
maximum touches both branches from above, so both derivatives agree.
This is an actual test-function integration identity, rather than a
formula valid off the switching set. -/
namespace EMClassification.Tod3.SwitchedFlux

open Set Filter MeasureTheory
noncomputable section

def selectedDerivative (A B : ℝ→ℝ) (x : ℝ) : ℝ :=
  if B x ≤ A x then deriv A x else deriv B x

theorem maximum_is_AC {A B : ℝ→ℝ} {a b : ℝ}
    (ha : AbsolutelyContinuousOnInterval A a b)
    (hb : AbsolutelyContinuousOnInterval B a b) :
    AbsolutelyContinuousOnInterval (fun x => max (A x) (B x)) a b := by
  have hn : LipschitzWith 1 (fun x : ℝ => ‖x‖) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simpa only [NNReal.coe_one,one_mul,Real.dist_eq,Real.norm_eq_abs] using dist_norm_norm_le x y
  have hc := hn.comp_absolutelyContinuousOnInterval
    (ha.sub hb)
  have hp : AbsolutelyContinuousOnInterval (fun x => |A x-B x|) a b := by
    simpa [Function.comp_def,Real.norm_eq_abs] using hc
  have ht := ((ha.add hb).add hp).const_mul (1/2)
  refine ht.congr fun x _ => ?_
  change (1/2:ℝ)*(A x+B x+|A x-B x|) = max (A x) (B x)
  by_cases h : B x ≤ A x
  · rw [abs_of_nonneg (sub_nonneg.mpr h),max_eq_left h]
    ring
  · have h' := (lt_of_not_ge h).le
    rw [abs_of_nonpos (sub_nonpos.mpr h'),max_eq_right h']
    ring

theorem branch_deriv_of_differentiable_max {A B : ℝ→ℝ} {x : ℝ}
    (hA : DifferentiableAt ℝ A x) (hB : DifferentiableAt ℝ B x)
    (hM : DifferentiableAt ℝ (fun y => max (A y) (B y)) x) :
    deriv (fun y => max (A y) (B y)) x = selectedDerivative A B x := by
  unfold selectedDerivative
  split
  · next h =>
    have l : IsLocalMin (fun y => max (A y) (B y)-A y) x :=
      Eventually.of_forall fun y => by
        change max (A x) (B x)-A x ≤ max (A y) (B y)-A y
        rw [max_eq_left h, sub_self]
        exact sub_nonneg.mpr (le_max_left _ _)
    exact sub_eq_zero.mp (l.hasDerivAt_eq_zero (hM.hasDerivAt.sub hA.hasDerivAt))
  · next h =>
    have l : IsLocalMin (fun y => max (A y) (B y)-B y) x :=
      Eventually.of_forall fun y => by
        change max (A x) (B x)-B x ≤ max (A y) (B y)-B y
        rw [max_eq_right (lt_of_not_ge h).le,sub_self]
        exact sub_nonneg.mpr (le_max_right _ _)
    exact sub_eq_zero.mp (l.hasDerivAt_eq_zero (hM.hasDerivAt.sub hB.hasDerivAt))

/-- Test the actual selected coefficient times the smooth component of
the spatial electric field (including a smooth volume density). -/
theorem selected_flux_weak_test {A B E φ : ℝ→ℝ} {a b : ℝ}
    (hA : ContDiff ℝ 1 A) (hB : ContDiff ℝ 1 B)
    (hE : ContDiff ℝ 1 E) (hφ : ContDiff ℝ 1 φ)
    (ba : φ a = 0) (bb : φ b = 0) :
    (∫ x in a..b, (max (A x) (B x) * E x) * deriv φ x) =
      -(∫ x in a..b, (selectedDerivative A B x*E x +
        max (A x) (B x)*deriv E x) * φ x) := by
  let M : ℝ→ℝ := fun x => max (A x) (B x)
  have Mac : AbsolutelyContinuousOnInterval M a b :=
    maximum_is_AC hA.contDiffOn.absolutelyContinuousOnInterval
      hB.contDiffOn.absolutelyContinuousOnInterval
  have Pac := Mac.fun_mul (hE.contDiffOn.absolutelyContinuousOnInterval (a:=a) (b:=b))
  have φac : AbsolutelyContinuousOnInterval φ a b := hφ.contDiffOn.absolutelyContinuousOnInterval
  have part := Pac.integral_mul_deriv_eq_deriv_mul φac
  change (∫ x in a..b, (M x * E x) * deriv φ x) =
       -(∫ x in a..b, (selectedDerivative A B x*E x+M x*deriv E x)*φ x)
  have hd : (∫ x in a..b, deriv (fun y => M y*E y) x*φ x) =
      (∫ x in a..b, (selectedDerivative A B x*E x+M x*deriv E x)*φ x) := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [Mac.ae_differentiableAt] with x hx i
    have d := hx (uIoc_subset_uIcc i)
    have dE := hE.differentiable (by decide) x
    have dm := (d.hasDerivAt.mul dE.hasDerivAt).deriv
    have m := branch_deriv_of_differentiable_max (hA.differentiable (by decide) x)
      (hB.differentiable (by decide) x) d
    change deriv M x = selectedDerivative A B x at m
    change deriv (M*E) x * φ x = _
    rw [dm,m]
  rw [ba,bb,mul_zero,mul_zero,sub_zero,zero_sub,hd] at part
  exact part

#print axioms maximum_is_AC
#print axioms branch_deriv_of_differentiable_max
#print axioms selected_flux_weak_test

end
end EMClassification.Tod3.SwitchedFlux
