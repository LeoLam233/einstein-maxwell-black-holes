import integration_tod3.StationaryRankMetric
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.NoncommRing

/-! C30R L3073–3082. The angular derivative, rank-one generator,
and the metric conformal variation refer to one and the same A,w,D.
No transport through a zero of D is used. -/
namespace EMClassification.Tod3.StationaryTransform
open scoped BigOperators
noncomputable section

def actualZeta (D Ddot : ℝ) (w wdot : V4) : V4 := fun i=>wdot i-(Ddot/D)*w i

def actualRankDot (T : V4) (D Ddot : ℝ) (w wdot : V4) : R4 :=
  rankTerm T (fun i=>actualZeta D Ddot w wdot i/D)

theorem actual_rank_angleDiff (T : V4) (D : ℝ→ℝ) (w : ℝ→V4) (θ Ddot : ℝ) (wdot : V4)
    (D0 : D θ≠0) (hD : HasDerivAt D Ddot θ)
    (hw : ∀ i,HasDerivAt (fun t=>w t i) (wdot i) θ) (i j : Ix4) :
    HasDerivAt (fun t=>actualRankA T (w t) (D t) i j)
      (actualRankDot T (D θ) Ddot (w θ) wdot i j) θ := by
  let z := actualZeta (D θ) Ddot (w θ) wdot
  let q : ℝ := (wdot j*D θ-w θ j*Ddot)/(D θ)^2
  have hquo : HasDerivAt (fun t=>w t j/D t) q θ := (hw j).div hD D0
  have hmul : HasDerivAt (fun t=>T i*(w t j/D t)) (T i*q) θ := by
    have h0 : HasDerivAt (fun _ : ℝ=>T i) 0 θ := hasDerivAt_const θ _
    have h1 : HasDerivAt (fun t=>T i*(w t j/D t))
        (0*(w θ j/D θ)+T i*q) θ := h0.mul hquo
    simpa only [zero_mul,zero_add] using h1
  have hprod : HasDerivAt (fun t=>(1:R4) i j+T i*(w t j/D t)) (T i*q) θ := by
    have h0 : HasDerivAt (fun _ : ℝ=>(1:R4) i j) 0 θ := hasDerivAt_const θ _
    have h1 : HasDerivAt (fun t=>(1:R4) i j+T i*(w t j/D t)) (0+T i*q) θ := h0.add hmul
    simpa only [zero_add] using h1
  have hval (t : ℝ) : actualRankA T (w t) (D t) i j =
      (1:R4) i j+T i*(w t j/D t) := by simp only [actualRankA,Matrix.add_apply,rankTerm_slot]
  simp_rw [hval]
  unfold actualRankDot
  rw [rankTerm_slot]
  have hz : (z j/D θ)=q := by
    unfold z actualZeta q
    field_simp
  rw [hz]
  exact hprod

theorem actual_rank_generator (T w wdot : V4) (D Ddot : ℝ) (D0 : D≠0)
    (hw : (∑ i,T i*w i)=1-D) :
    actualRankDot T D Ddot w wdot =
      actualRankA T w D * rankTerm T (actualZeta D Ddot w wdot) := by
  unfold actualRankDot actualRankA
  rw [add_mul,one_mul]
  ext i j
  rw [Matrix.add_apply,rankTerm_comp]
  simp only [rankTerm_slot]
  have hs : (∑ i,w i/D*T i)=(1-D)/D := by
    rw [←hw,div_eq_mul_inv,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hs]
  field_simp
  ring

theorem actual_moving_inverse_pull (T w wdot : V4) (D Ddot : ℝ) (D0 : D≠0)
    (hw : (∑ i,T i*w i)=1-D) :
    (actualRankA T w D)⁻¹*actualRankDot T D Ddot w wdot =
      rankTerm T (actualZeta D Ddot w wdot) := by
  rw [actual_rank_generator T w wdot D Ddot D0 hw,←mul_assoc,
    actual_rank_inverse T w D D0 hw,actual_rank_left_inverse T w D D0 hw,one_mul]

theorem actual_rank_generator_time (T w wdot : V4) (D Ddot : ℝ) (D0 : D≠0)
    (h : (∑ i,T i*w i)=1-D) (hd : (∑ i,T i*wdot i)= -Ddot) :
    Ddot/D+(∑ i,T i*actualZeta D Ddot w wdot i)=0 := by
  have ez :
      (∑ i,T i*actualZeta D Ddot w wdot i)=
        (∑ i,T i*wdot i)-(Ddot/D)*(∑ i,T i*w i) := by
    unfold actualZeta
    simp only [Finset.mul_sum,←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [ez,hd,h]
  field_simp
  ring

def metricFamilyJet (g A Ad : R4) (D Ddot : ℝ) : R4 :=
  Ddot • (A.transpose*g*A) + D • (Ad.transpose*g*A+A.transpose*g*Ad)

theorem actual_comoving_metric (g A M Ad : R4) (D Ddot : ℝ) (D0 : D≠0)
    (hAd : Ad=A*M) :
    metricFamilyJet g A Ad D Ddot -
      (M.transpose*(D • (A.transpose*g*A))+(D • (A.transpose*g*A))*M) =
      (Ddot/D) • (D • (A.transpose*g*A)) := by
  have L : M.transpose*(D • (A.transpose*g*A)) = D • (M.transpose*(A.transpose*g*A)) :=
    mul_smul_comm _ _ _
  have R : (D • (A.transpose*g*A))*M = D • ((A.transpose*g*A)*M) :=
    smul_mul_assoc _ _ _
  rw [metricFamilyJet,hAd,Matrix.transpose_mul,L,R,smul_smul,div_mul_cancel₀ _ D0]
  simp only [smul_add,mul_assoc]
  abel

#print axioms actual_rank_angleDiff
#print axioms actual_rank_generator
#print axioms actual_moving_inverse_pull
#print axioms actual_rank_generator_time
#print axioms actual_comoving_metric
end
end EMClassification.Tod3.StationaryTransform

