import integration_tod3.PhysicalRankOne
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! C30R L5140–5157 and L5385–5415. Actual pointwise inverse on the
tangent, metric and electromagnetic two-form of the identified round
cylinder. No division by the norm of the stationary field or by β. -/
namespace EMClassification.Tod3.Inverse

open EMClassification.StationaryRotation

noncomputable section

abbrev V4 := Fin 4→ℝ

def station : V4 := ![1,0,0,0]
def sigmaQ (r a c : ℝ) : ℝ := r^2+a^2*c^2
def Dscale (r a c : ℝ) : ℝ := (sigmaQ r a c)⁻¹
def fiberW (r a c s : ℝ) : V4 →ₗ[ℝ] ℝ :=
  (1-Dscale r a c) • LinearMap.proj 0+(Dscale r a c*a*s^2) • LinearMap.proj 3

def η (a s : ℝ) (v : V4) : ℝ := v 0-a*s^2*v 3
def ξ (r a : ℝ) (v : V4) : ℝ := (r^2+a^2)*v 3-a*v 0

theorem sigma_pos {r a c : ℝ} (rp : 0<r) : 0<sigmaQ r a c :=
  add_pos_of_pos_of_nonneg (sq_pos_of_pos rp) (mul_nonneg (sq_nonneg a) (sq_nonneg c))

theorem exact_stationary_w (r a c s : ℝ) : fiberW r a c s station=1-Dscale r a c := by
  simp [fiberW,station]

def invCylinder (r a c s : ℝ) (v : V4) : V4 :=
  rankOneInv station (fiberW r a c s) v

theorem pulled_time_exact (r a c s : ℝ) (v : V4) :
    invCylinder r a c s v 0=Dscale r a c*η a s v := by
  simp [invCylinder,rankOneInv,station,fiberW,η,Pi.sub_apply,smul_eq_mul]
  ring

theorem pulled_base_coordinates (r a c s : ℝ) (v : V4) :
    invCylinder r a c s v 1=v 1 ∧ invCylinder r a c s v 2=v 2 ∧ invCylinder r a c s v 3=v 3 := by
  simp [invCylinder,rankOneInv,station,Pi.sub_apply,smul_eq_mul]

theorem pulled_rotating_angle_exact {r a c s : ℝ} (rp : 0<r) (circle : s^2+c^2=1) (v : V4) :
    invCylinder r a c s v 3-a*invCylinder r a c s v 0=Dscale r a c*ξ r a v := by
  rw [(pulled_base_coordinates r a c s v).2.2,pulled_time_exact]
  unfold Dscale sigmaQ η ξ
  have δ : r^2+a^2*c^2 ≠ 0 := (sigma_pos (a:=a) (c:=c) rp).ne'
  field_simp [δ]
  linear_combination a^2*v 3*circle

def cylinderMetric (Δ a s : ℝ) (v w : V4) : ℝ :=
  -Δ*v 0*w 0+v 1*w 1/Δ+v 2*w 2+s^2*(v 3-a*v 0)*(w 3-a*w 0)

def knMetric (Δ r a c s : ℝ) (v w : V4) : ℝ :=
  (-Δ*η a s v*η a s w+s^2*ξ r a v*ξ r a w)/(sigmaQ r a c)+
    sigmaQ r a c*(v 1*w 1/Δ+v 2*w 2)

theorem actual_original_metric_after_inverse {Δ r a c s : ℝ} (Δp : 0<Δ) (rp : 0<r) (circle : s^2+c^2=1)
    (g : V4→V4→ℝ)
    (forward : ∀ v w, cylinderMetric Δ a s v w =
      Dscale r a c*g (rankOne station (fiberW r a c s) (Dscale r a c) v)
        (rankOne station (fiberW r a c s) (Dscale r a c) w)) :
    ∀ v w,g v w=knMetric Δ r a c s v w := by
  have p : 0<Dscale r a c := inv_pos.2 (sigma_pos rp)
  have ri := rank_one_right_inv station (fiberW r a c s) p.ne' (exact_stationary_w r a c s)
  intro v w
  have re := forward (invCylinder r a c s v) (invCylinder r a c s w)
  have riv : rankOne station (fiberW r a c s) (Dscale r a c) (invCylinder r a c s v)=v := ri v
  have riw : rankOne station (fiberW r a c s) (Dscale r a c) (invCylinder r a c s w)=w := ri w
  rw [riv,riw] at re
  have bv := pulled_base_coordinates r a c s v
  have bw := pulled_base_coordinates r a c s w
  unfold cylinderMetric at re
  rw [bv.1,bw.1,bv.2.1,bw.2.1,pulled_rotating_angle_exact rp circle,
    pulled_rotating_angle_exact rp circle,pulled_time_exact,pulled_time_exact] at re
  unfold Dscale at re
  unfold knMetric
  have δ := (sigma_pos (a:=a) (c:=c) rp).ne'
  field_simp [δ,Δp.ne'] at re ⊢
  linear_combination -re

def wedgeEval (a b : V4→ℝ) (v w : V4) : ℝ := a v*b w-a w*b v

def cylinderSelfDual (a s : ℝ) (v w : V4) : ℂ :=
  (wedgeEval (fun y=>y 1) (fun y=>y 0) v w : ℂ)+
  Complex.I*(s*wedgeEval (fun y=>y 2) (fun y=>y 3-a*y 0) v w : ℝ)

def knWedges (r a s : ℝ) (v w : V4) : ℂ :=
  (wedgeEval (fun y=>y 1) (η a s) v w : ℂ)+
  Complex.I*(s*wedgeEval (fun y=>y 2) (ξ r a) v w : ℝ)

theorem exact_pulled_self_dual {r a c s : ℝ} (rp : 0<r) (circle : s^2+c^2=1) (v w : V4) :
    cylinderSelfDual a s (invCylinder r a c s v) (invCylinder r a c s w)=
      (Dscale r a c : ℂ)*knWedges r a s v w := by
  have bv := pulled_base_coordinates r a c s v
  have bw := pulled_base_coordinates r a c s w
  unfold cylinderSelfDual knWedges wedgeEval
  dsimp only
  rw [bv.1,bw.1,bv.2.1,bw.2.1,pulled_rotating_angle_exact rp circle,
    pulled_rotating_angle_exact rp circle,pulled_time_exact,pulled_time_exact]
  push_cast
  ring

def knU (r a c : ℝ) : ℂ := (Complex.mk r (a*c))⁻¹

theorem exact_kn_self_dual (r a c s β : ℝ) (rp : 0<r) (circle : s^2+c^2=1) (U : ℂ)
    (Du : (Dscale r a c : ℂ)=U*star U) (Un : star U≠0)
    (F : V4→V4→ℂ)
    (given : ∀ v w,F v w=(β:ℂ)*(U/star U)*
      cylinderSelfDual a s (invCylinder r a c s v) (invCylinder r a c s w)) :
    ∀ v w,F v w=(β:ℂ)*U^2*knWedges r a s v w := by
  intro v w
  rw [given,exact_pulled_self_dual rp circle,Du]
  field_simp [Un]

theorem exact_real_kn_field {r a c s β : ℝ} (rp : 0<r) (v w : V4) :
    ((β:ℂ)*(knU r a c)^2*knWedges r a s v w).re =
      β/(sigmaQ r a c)^2*((r^2-a^2*c^2)*wedgeEval (fun y=>y 1) (η a s) v w+
      2*a*r*c*s*wedgeEval (fun y=>y 2) (ξ r a) v w) := by
  have p : sigmaQ r a c≠0 := (sigma_pos rp).ne'
  have e : Complex.normSq (Complex.mk r (a*c))=sigmaQ r a c := by
    unfold Complex.normSq sigmaQ
    simp
    ring
  unfold knU knWedges
  simp only [pow_two,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
    Complex.I_re,Complex.I_im,Complex.ofReal_re,Complex.ofReal_im,Complex.inv_re,Complex.inv_im,
    e]
  rw [←pow_two]
  field_simp [p]
  ring

#print axioms pulled_time_exact
#print axioms pulled_rotating_angle_exact
#print axioms actual_original_metric_after_inverse
#print axioms exact_pulled_self_dual
#print axioms exact_kn_self_dual
#print axioms exact_real_kn_field

end
end EMClassification.Tod3.Inverse
