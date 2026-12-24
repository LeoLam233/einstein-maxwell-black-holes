import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

/-! C30R L3038–3045. Exact exterior-calculus core for the stationary
rotation. All arguments are the same point's actual coordinate
values and first jets; the next chart layer realizes these jets
with the actual Fréchet derivatives. -/
namespace EMClassification.Tod3.StationaryTransform

open scoped BigOperators
noncomputable section

abbrev Ix := Fin 4
abbrev One := Ix→ℂ
abbrev Two := Ix→Ix→ℂ
abbrev Three := Ix→Ix→Ix→ℂ
abbrev Four := Ix→Ix→Ix→Ix→ℂ

def skew (Z : Two) : Prop := ∀ i j,Z i j= -Z j i
def wedge11 (w p : One) : Two := fun i j => w i*p j-w j*p i
def wedge12 (w : One) (Z : Two) : Three :=
  fun i j k => w i*Z j k+w j*Z k i+w k*Z i j
def wedge22 (C Z : Two) : Four := fun a i j k =>
  C a i*Z j k-C a j*Z i k+C a k*Z i j+
    C j k*Z a i-C i k*Z a j+C i j*Z a k

def iTwo (T : One) (Z : Two) : One := fun i => ∑ a,T a*Z a i
def iFour (T : One) (W : Four) : Three := fun i j k => ∑ a,T a*W a i j k

def dOne (Dw : Ix→One) : Two := fun i j => Dw i j-Dw j i
def dTwo (DZ : Ix→Two) : Three := fun i j k => DZ i j k+DZ j k i+DZ k i j

def subtractComplexField (L C : Two) (Φ : ℂ) : Two := fun i j=>L i j-Φ*C i j
def subtractComplexFieldJet (DL DC : Ix→Two) (C : Two) (Φ : ℂ) (p : One) : Ix→Two :=
  fun i j k => DL i j k-p i*C j k-Φ*DC i j k

def newField (χbar : ℂ) (Z : Two) (w p : One) : Two :=
  fun i j => χbar*Z i j+wedge11 w p i j

def newFieldJet (χbar : ℂ) (Dχbar w p : One) (Z : Two) (DZ : Ix→Two) (Dw Dp : Ix→One) :
    Ix→Two := fun i j k =>
      Dχbar i*Z j k+χbar*DZ i j k+wedge11 (Dw i) p j k+wedge11 w (Dp i) j k

theorem interior_of_wedge22 (T : One) (C Z : Two) (Cs : skew C) (Zs : skew Z) (i j k : Ix) :
    iFour T (wedge22 C Z) i j k =
      wedge12 (iTwo T C) Z i j k+wedge12 (iTwo T Z) C i j k := by
  unfold iFour iTwo wedge22 wedge12
  rw [Zs i k,Cs i k]
  simp only [Finset.sum_mul, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  ring

theorem exterior_subtract_closed (_L C : Two) (DL DC : Ix→Two) (Φ : ℂ) (p : One)
    (Lc : dTwo DL=0) (Cc : dTwo DC=0) (i j k : Ix) :
    dTwo (subtractComplexFieldJet DL DC C Φ p) i j k = -wedge12 p C i j k := by
  have el : DL i j k+DL j k i+DL k i j=0 := congrArg (fun Q : Three => Q i j k) Lc
  have ec : DC i j k+DC j k i+DC k i j=0 := congrArg (fun Q : Three => Q i j k) Cc
  unfold subtractComplexFieldJet dTwo wedge12
  linear_combination el-Φ*ec

theorem exterior_newField_exact (χbar : ℂ) (Dχbar w p : One) (Z : Two)
    (DZ : Ix→Two) (Dw Dp : Ix→One) (i j k : Ix) :
    dTwo (newFieldJet χbar Dχbar w p Z DZ Dw Dp) i j k =
      wedge12 Dχbar Z i j k+χbar*dTwo DZ i j k+
        wedge12 p (dOne Dw) i j k-wedge12 w (dOne Dp) i j k := by
  unfold dTwo newFieldJet wedge11 wedge12 dOne
  ring

theorem actual_auxiliary_Maxwell_closed_at
    (χ χbar Φ : ℂ) (T p w Dχbar : One) (L C Cbar : Two)
    (DL DC : Ix→Two) (Dw Dp : Ix→One)
    (Zs : skew (subtractComplexField L C Φ)) (bs : skew Cbar)
    (Lc : dTwo DL=0) (Cc : dTwo DC=0)
    (pot : dOne Dp=0)
    (primitive : ∀ i j, dOne Dw i j=χbar*C i j+χ*Cbar i j)
    (c0 : iTwo T Cbar=Dχbar)
    (z0 : ∀ i,iTwo T (subtractComplexField L C Φ) i=χ*p i)
    (orthog : wedge22 Cbar (subtractComplexField L C Φ)=0) :
    dTwo (newFieldJet χbar Dχbar w p (subtractComplexField L C Φ)
      (subtractComplexFieldJet DL DC C Φ p) Dw Dp)=0 := by
  funext i j k
  have t := interior_of_wedge22 T Cbar (subtractComplexField L C Φ) bs Zs i j k
  rw [orthog,c0] at t
  have iz : iTwo T (subtractComplexField L C Φ) = fun i=>χ*p i := funext z0
  rw [iz] at t
  have zero : iFour T 0 i j k=0 := by simp [iFour]
  rw [zero] at t
  rw [exterior_newField_exact,exterior_subtract_closed L C DL DC Φ p Lc Cc, pot]
  change _=0
  unfold wedge12 at t ⊢
  rw [primitive j k,primitive k i,primitive i j]
  simp only [Pi.zero_apply,mul_zero,add_zero,sub_zero]
  linear_combination -t

#print axioms interior_of_wedge22
#print axioms exterior_subtract_closed
#print axioms exterior_newField_exact
#print axioms actual_auxiliary_Maxwell_closed_at

end
end EMClassification.Tod3.StationaryTransform
