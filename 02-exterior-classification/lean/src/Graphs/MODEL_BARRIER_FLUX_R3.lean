import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! C30R §7.6 both model radial fluxes. The leading negative term
really controls the exact nonlinear flux: differentiating the
positive spacelike denominator contributes a second term of the
same sign. This precedes perturbing by the real metric error. -/
namespace EMClassification.Tod4
open Set
noncomputable section

def graphBarrierModelFlux (A c u v : ℝ) (r : ℝ) : ℝ :=
  (-A)*r^u / Real.sqrt (1-c*r^v)

theorem graphBarrierModelFlux_exact (A c u v r : ℝ)
    (hr : 0<r) (hD : 0 < 1-c*r^v) :
    let d := Real.sqrt (1-c*r^v)
    HasDerivAt (graphBarrierModelFlux A c u v)
      (((-A)*u*r^(u-1)*d - (-A)*r^u*(-(c*v*r^(v-1))/(2*d)))/d^2) r := by
  let d := Real.sqrt (1-c*r^v)
  have hu := Real.hasDerivAt_rpow_const (p:=u) (x:=r) (Or.inl hr.ne')
  have hv := Real.hasDerivAt_rpow_const (p:=v) (x:=r) (Or.inl hr.ne')
  have hnum : HasDerivAt (fun s : ℝ => (-A)*s^u) ((-A)*u*r^(u-1)) r := by
    convert hu.const_mul (-A) using 1
    ring
  have hden₀ : HasDerivAt (fun s : ℝ => 1-c*s^v) (-(c*v*r^(v-1))) r := by
    have h := (hasDerivAt_const r (1:ℝ)).sub (hv.const_mul c)
    have hF : ((fun _ : ℝ => (1:ℝ)) - fun y => c*y^v) = fun y => 1-c*y^v := rfl
    rw [hF,zero_sub] at h
    simpa only [mul_assoc] using h
  have hden : HasDerivAt (fun s : ℝ => Real.sqrt (1-c*s^v))
      (-(c*v*r^(v-1))/(2*d)) r := by
    exact hden₀.sqrt hD.ne'
  exact hnum.div hden (Real.sqrt_ne_zero'.mpr hD)

theorem graphBarrierModelFlux_negative_bound (A c u v r : ℝ)
    (hA : 0 ≤ A) (hc : 0 ≤ c) (hu : 0 < u) (hv : 0 < v)
    (hr : 0<r) (hD : 0 < 1-c*r^v) :
    deriv (graphBarrierModelFlux A c u v) r ≤ -A*u*r^(u-1) := by
  let d := Real.sqrt (1-c*r^v)
  have d0 : 0 < d := Real.sqrt_pos.2 hD
  have dr : d ≠ 0 := d0.ne'
  have d1 : d ≤ 1 := by
    have hd : d^2 = 1-c*r^v := Real.sq_sqrt hD.le
    have hcv : 0 ≤ c*r^v := mul_nonneg hc (Real.rpow_nonneg hr.le _)
    by_contra! hh
    nlinarith only [hd,hcv,sq_nonneg (d-1),hh]
  have h := (graphBarrierModelFlux_exact A c u v r hr hD).deriv
  change deriv (graphBarrierModelFlux A c u v) r =
    (((-A)*u*r^(u-1)*d - (-A)*r^u*(-(c*v*r^(v-1))/(2*d)))/d^2) at h
  rw [h]
  have ha : (-A)*u*r^(u-1) ≤ 0 := by
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hA) hu.le)
      (Real.rpow_nonneg hr.le _)
  have hb : 0 ≤ (-A)*r^u*(-(c*v*r^(v-1))/(2*d)) := by
    refine mul_nonneg_of_nonpos_of_nonpos
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hA) (Real.rpow_nonneg hr.le _)) ?_
    have hcv : 0 ≤ c*v*r^(v-1) := by positivity
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hcv) (by positivity)
  calc
    _ ≤ ((-A)*u*r^(u-1)*d)/d^2 :=
      div_le_div_of_nonneg_right (sub_le_self _ hb) (sq_nonneg _)
    _ = ((-A)*u*r^(u-1))/d := by field_simp
    _ ≤ _ := (div_le_iff₀ d0).2 (by nlinarith only [mul_le_mul_of_nonpos_left d1 ha])

theorem degenerateGraphBarrierModelFlux_neg
    (A C p x : ℝ) (hA : 0 ≤ A) (hC : 0 ≤ C) (hp : 0 < p) (hp1 : p < 1)
    (hx : 0 < x) (hD : 0 < 1-(C*p)^2*x^(2-2*p)) :
    deriv (graphBarrierModelFlux (A*C*p) ((C*p)^2) (2-p) (2-2*p)) x ≤
      -(A*C*p)*(2-p)*x^(1-p) := by
  have h := graphBarrierModelFlux_negative_bound (A*C*p) ((C*p)^2) (2-p) (2-2*p) x
    (by positivity) (sq_nonneg _) (by linarith only [hp1]) (by linarith only [hp1]) hx hD
  rwa [show 2-p-1=1-p by ring] at h

theorem nondegenerateGraphBarrierModelFlux_neg
    (A κ C p ρ : ℝ) (hA : 0 ≤ A) (hC : 0 ≤ C) (hp : 0 < p)
    (hr : 0 < ρ) (hD : 0 < 1-(κ*C*p)^2*ρ^(2*p)) :
    deriv (graphBarrierModelFlux (A*C*p) ((κ*C*p)^2) (p+1) (2*p)) ρ ≤
      -(A*C*p)*(p+1)*ρ^p := by
  have h := graphBarrierModelFlux_negative_bound (A*C*p) ((κ*C*p)^2) (p+1) (2*p) ρ
    (by positivity) (sq_nonneg _) (by positivity) (by positivity) hr hD
  simpa only [add_sub_cancel_right] using h

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.graphBarrierModelFlux_exact
#print axioms EMClassification.Tod4.graphBarrierModelFlux_negative_bound
#print axioms EMClassification.Tod4.degenerateGraphBarrierModelFlux_neg
#print axioms EMClassification.Tod4.nondegenerateGraphBarrierModelFlux_neg