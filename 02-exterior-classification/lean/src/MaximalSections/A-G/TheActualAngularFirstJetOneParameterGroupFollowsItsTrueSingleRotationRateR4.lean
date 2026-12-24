import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Normed.Algebra.Basic
import Mathlib.Tactic

namespace EMClassification.Tod4
open Set Function
open scoped Topology ContDiff
noncomputable section
set_option autoImplicit false

private theorem actualCurveConstantFromZeroDerivatives
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (f : ℝ→V)
    (D : ∀ x,HasDerivAt f (0:V) x) (t : ℝ) : f t=f 0 := by
  let g (s : ℝ) := f (s*t)
  have G (s : ℝ) : HasDerivAt g 0 s := by
    have M : HasDerivAt (fun r : ℝ=>r*t) t s := by
      simpa only [id_eq,one_mul] using (hasDerivAt_id s).mul_const t
    have h := (D (s*t)).scomp s M
    change HasDerivAt (fun z : ℝ => f (z*t)) (t • (0:V)) s at h
    simpa only [g,smul_zero] using h
  have H := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (f:=g) (fun s _=>(G s).hasDerivWithinAt) (fun s _=>le_of_eq (norm_zero : ‖(0:V)‖=0))
  have z : ‖f t-f 0‖≤0 := by simpa only [g,one_mul,zero_mul] using H
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm z (norm_nonneg _)))

variable {E : Type*} [NormedRing E] [NormedAlgebra ℝ E]

/-- The literal exponential of a planar real skew isometry generator
in its own actual tangent space. The real initial phase and the unit
identity are inherited from the actual group, not fitted to a round
coordinate system on the angular surface. -/
def c30rTod5ActualAngularJetRotation (A : E) (rate t : ℝ) : E :=
  Real.cos (rate*t) • (1:E) + (Real.sin (rate*t)/rate) • A

private theorem actualAngularJetRotation_hasOwnBothDerivatives
    (A : E) (rate : ℝ) (rate_ne : rate≠0) (sq : A*A=(-(rate^2)) • (1:E)) (t : ℝ) :
    let F := c30rTod5ActualAngularJetRotation A rate
    HasDerivAt F (F t*A) t ∧ HasDerivAt F (A*F t) t := by
  intro F
  let a := Real.cos (rate*t)
  let b := Real.sin (rate*t)
  have r : HasDerivAt (fun x : ℝ=>rate*x) rate t := by
    simpa only [id_eq,mul_one] using (hasDerivAt_id t).const_mul rate
  have cv : HasDerivAt (fun x : ℝ=>Real.cos (rate*x)) (-b*rate) t :=
    (Real.hasDerivAt_cos (rate*t)).comp t r
  have sn : HasDerivAt (fun x : ℝ=>Real.sin (rate*x)/rate) a t := by
    have D : HasDerivAt (fun x : ℝ=>Real.sin (rate*x)) (a*rate) t :=
      (Real.hasDerivAt_sin (rate*t)).comp t r
    have e : (a*rate)/rate=a := by field_simp [rate_ne]
    simpa only [e] using D.div_const rate
  have D : HasDerivAt F ((-b*rate) • (1:E)+a • A) t := (cv.smul_const (1:E)).add (sn.smul_const A)
  have brate : (b/rate)*(-(rate^2))= -b*rate := by field_simp [rate_ne] <;> ring
  have right : F t*A=(-b*rate) • (1:E)+a • A := by
    change (a • (1:E)+(b/rate) • A)*A=_
    rw [add_mul,smul_mul_assoc,smul_mul_assoc,one_mul,sq,smul_smul,brate,add_comm]
  have left : A*F t=(-b*rate) • (1:E)+a • A := by
    change A*(a • (1:E)+(b/rate) • A)=_
    rw [mul_add,mul_smul_comm,mul_smul_comm,mul_one,sq,smul_smul,brate,add_comm]
  exact ⟨right.symm ▸ D,left.symm ▸ D⟩

private theorem actualAngularJetRotation_invertsAtOppositeTime
    (A : E) (rate : ℝ) (rate_ne : rate≠0) (sq : A*A=(-(rate^2)) • (1:E)) (t : ℝ) :
    c30rTod5ActualAngularJetRotation A rate (-t)*c30rTod5ActualAngularJetRotation A rate t=1 := by
  let L := c30rTod5ActualAngularJetRotation A rate
  let g (s : ℝ) := L (-s)*L s
  have D (s : ℝ) : HasDerivAt g 0 s := by
    have n : HasDerivAt (fun t : ℝ=>-t) (-1:ℝ) s := (hasDerivAt_id s).neg
    have H := ((actualAngularJetRotation_hasOwnBothDerivatives A rate rate_ne sq (-s)).1).scomp s n
    have H' : HasDerivAt (fun t=>L (-t)) (-(L (-s)*A)) s := by
      change HasDerivAt (fun t : ℝ => L (-t)) ((-1:ℝ) • (L (-s)*A)) s at H
      simpa only [neg_smul,one_smul] using H
    have D := H'.mul (actualAngularJetRotation_hasOwnBothDerivatives A rate rate_ne sq s).2
    change HasDerivAt (fun s : ℝ => L (-s)*L s) _ s at D
    simpa only [g,neg_mul,mul_assoc,neg_add_cancel,L] using D
  have e := actualCurveConstantFromZeroDerivatives g D t
  simpa only [g,L,neg_zero,c30rTod5ActualAngularJetRotation,mul_zero,Real.cos_zero,Real.sin_zero,zero_div,
    zero_smul,one_smul,add_zero,one_mul] using e

/-- Read the angular first jet on one genuine fixed physical tangent
plane. A one-parameter group differentiable at zero with measured
generator μA, where A²=-rate² on that *same* plane, has its full
all-time first jet in the one normalized rotation. In particular,
the two independent geometric flows whose generator multipliers
are 1 and k read the same physical angular rotations at t and kt. -/
theorem c30rTod5_the_same_actual_angular_first_jet_group_is_its_literal_rotation_at_every_time
    (A : E) (rate : ℝ) (rateP : 0<rate) (sq : A*A=(-(rate^2)) • (1:E))
    (P : ℝ→E) (group : ∀ s t,P (s+t)=P s*P t) (one : P 0=1)
    (μ : ℝ) (D0 : HasDerivAt P (μ • A) 0) :
    ∀ t,P t=c30rTod5ActualAngularJetRotation A rate (μ*t) := by
  let L := c30rTod5ActualAngularJetRotation A rate
  have D (t : ℝ) : HasDerivAt P (P t*(μ • A)) t := by
    have D' : HasDerivAt P (μ • A) (t - t) := (sub_self t).symm ▸ D0
    have E : (fun s : ℝ=>P t*P (s-t))=P := by
      funext s
      rw [←group,show t+(s-t)=s by ring]
    have shift : HasDerivAt (fun a : ℝ=>P (a-t)) (μ • A) t :=
      HasDerivAt.comp_sub_const t t D'
    have V := shift.const_mul (P t)
    change HasDerivAt (fun s : ℝ=>P t*P (s-t)) _ t at V
    simpa only [E,one_smul] using V
  let g (t : ℝ) := P t*L (-(μ*t))
  have d (s : ℝ) : HasDerivAt g 0 s := by
    have v : HasDerivAt (fun t : ℝ=> -(μ*t)) (-μ) s := by
      simpa only [id_eq,mul_one,neg_mul] using ((hasDerivAt_id s).const_mul (-μ))
    have d₁ := ((actualAngularJetRotation_hasOwnBothDerivatives A rate rateP.ne' sq (-(μ*s))).2).scomp s v
    have d₂ : HasDerivAt (fun t=>L (-(μ*t))) ((-μ) • (A*L (-(μ*s)))) s := d₁
    have d₃ := (D s).mul d₂
    change HasDerivAt (fun t : ℝ => P t*L (-(μ*t))) _ s at d₃
    simpa only [g,smul_mul_assoc,mul_smul_comm,neg_smul,neg_mul,mul_neg,mul_assoc,add_neg_cancel,L] using d₃
  intro t
  have O : P t*L (-(μ*t))=1 := by
    have c := actualCurveConstantFromZeroDerivatives g d t
    simpa only [g,one,L,mul_zero,neg_zero,c30rTod5ActualAngularJetRotation,Real.cos_zero,Real.sin_zero,
      zero_div,zero_smul,one_smul,add_zero,one_mul] using c
  have E := actualAngularJetRotation_invertsAtOppositeTime A rate rateP.ne' sq (μ*t)
  change L (-(μ*t))*L (μ*t)=1 at E
  change P t=L (μ*t)
  calc
    P t=P t*(L (-(μ*t))*L (μ*t)) := by rw [E,mul_one]
    _=L (μ*t) := by rw [←mul_assoc,O,one_mul]

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.c30rTod5_the_same_actual_angular_first_jet_group_is_its_literal_rotation_at_every_time
