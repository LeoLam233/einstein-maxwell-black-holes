import TOD2_REALIZATION_MP_ACTUAL_LAPLACE_ZERO_R4
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! Exact spatial conformal Ricci and static lapse algebra
of C30R §9.2. u is the actual log H jet in the downstream
consumer; Euclidean harmonicity needed is tr Hess u+|du|²=0. -/
namespace EMClassification
open Matrix
open scoped Matrix BigOperators
noncomputable section
set_option maxRecDepth 4600
set_option maxHeartbeats 4000000

abbrev MPIndex := Fin 3

def mpStaticDelta (i j : MPIndex) : ℝ := if i=j then 1 else 0

def mpStaticConformalGamma (u : MPIndex→ℝ) (k i j : MPIndex) : ℝ :=
  u i*mpStaticDelta k j+u j*mpStaticDelta k i-u k*mpStaticDelta i j

def mpStaticConformalGammaD (u : Matrix MPIndex MPIndex ℝ) (l k i j : MPIndex) : ℝ :=
  u l i*mpStaticDelta k j+u l j*mpStaticDelta k i-u l k*mpStaticDelta i j

def mpStaticConformalSpatialRicci (u : MPIndex→ℝ) (du : Matrix MPIndex MPIndex ℝ)
    (i j : MPIndex) : ℝ :=
  (∑k:MPIndex,(mpStaticConformalGammaD du k k i j-mpStaticConformalGammaD du j k i k))+
    ∑k:MPIndex,∑l:MPIndex,
      (mpStaticConformalGamma u k k l*mpStaticConformalGamma u l i j-
      mpStaticConformalGamma u k j l*mpStaticConformalGamma u l i k)

def mpStaticLapseHessianOverLapse (u : MPIndex→ℝ) (du : Matrix MPIndex MPIndex ℝ)
    (i j : MPIndex) : ℝ :=
  -du i j+u i*u j+∑k:MPIndex,mpStaticConformalGamma u k i j*u k

theorem norm_MP_actual_conformal_Ricci_expanded
    (u : MPIndex→ℝ) (w : Matrix MPIndex MPIndex ℝ)
    (sym : ∀i j,w i j=w j i) (i j : MPIndex) :
    mpStaticConformalSpatialRicci u w i j=
      -w i j+u i*u j-mpStaticDelta i j*((∑a:MPIndex,w a a)+(∑a:MPIndex,(u a)^2)) := by
  have deriv :
      (∑k:MPIndex,(mpStaticConformalGammaD w k k i j-mpStaticConformalGammaD w j k i k))=
      -w i j-mpStaticDelta i j*(∑k:MPIndex,w k k) := by
    fin_cases i <;> fin_cases j <;>
      norm_num [mpStaticConformalGammaD,mpStaticDelta,Fin.sum_univ_succ]
    all_goals linarith only [sym 0 1,sym 0 2,sym 1 2]
  have prod : (∑k:MPIndex,∑l:MPIndex,
      (mpStaticConformalGamma u k k l*mpStaticConformalGamma u l i j-
      mpStaticConformalGamma u k j l*mpStaticConformalGamma u l i k))=
      u i*u j-mpStaticDelta i j*(∑a:MPIndex,(u a)^2) := by
    fin_cases i <;> fin_cases j <;>
      norm_num [mpStaticConformalGamma,mpStaticDelta,Fin.sum_univ_succ]
    all_goals ring
  unfold mpStaticConformalSpatialRicci
  rw [deriv,prod]
  ring

theorem norm_MP_actual_lapse_covariant_Hessian_expanded
    (u : MPIndex→ℝ) (w : Matrix MPIndex MPIndex ℝ) (i j : MPIndex) :
    mpStaticLapseHessianOverLapse u w i j=
      -w i j+3*u i*u j-mpStaticDelta i j*(∑a:MPIndex,(u a)^2) := by
  fin_cases i <;> fin_cases j <;>
    norm_num [mpStaticLapseHessianOverLapse,mpStaticConformalGamma,mpStaticDelta,Fin.sum_univ_succ]
  all_goals ring

theorem norm_MP_actual_static_Einstein_and_lapse_from_exact_log_harmonic
    (u : MPIndex→ℝ) (w : Matrix MPIndex MPIndex ℝ)
    (sym : ∀i j,w i j=w j i)
    (harmonic : (∑a:MPIndex,w a a)+(∑a:MPIndex,(u a)^2)=0) :
    (∀i j,mpStaticConformalSpatialRicci u w i j-mpStaticLapseHessianOverLapse u w i j=
      -2*u i*u j+mpStaticDelta i j*(∑a:MPIndex,(u a)^2)) ∧
    (∑a:MPIndex,mpStaticLapseHessianOverLapse u w a a)=(∑a:MPIndex,(u a)^2) := by
  constructor
  · intro i j
    rw [norm_MP_actual_conformal_Ricci_expanded _ _ sym,
      norm_MP_actual_lapse_covariant_Hessian_expanded,harmonic]
    ring
  · simp_rw [norm_MP_actual_lapse_covariant_Hessian_expanded]
    simp [mpStaticDelta,Fin.sum_univ_succ] at harmonic ⊢
    nlinarith only [harmonic]

end
end EMClassification
#print axioms EMClassification.norm_MP_actual_conformal_Ricci_expanded
#print axioms EMClassification.norm_MP_actual_lapse_covariant_Hessian_expanded
#print axioms EMClassification.norm_MP_actual_static_Einstein_and_lapse_from_exact_log_harmonic
