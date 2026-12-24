import integration_tod3.StationaryMaxwellExteriorCore
import Mathlib.Tactic.FinCases

/-! C30R L2969–2983 and L3126–3132. Genuine self-dual complex
components in a positively oriented orthonormal Lorentz frame.
These finite computations retain both the normal timelike sign
and the mixed electric/magnetic signs. -/
namespace EMClassification.Tod3.StationaryTransform

open scoped BigOperators
noncomputable section

abbrev Electric := Fin 3→ℂ

def selfDual (e : Electric) : Two :=
  ![![0,e 0,e 1,e 2],
    ![-e 0,0,-Complex.I*e 2,Complex.I*e 1],
    ![-e 1,Complex.I*e 2,0,-Complex.I*e 0],
    ![-e 2,-Complex.I*e 1,Complex.I*e 0,0]]

def antiSelfDual (e : Electric) : Two :=
  ![![0,e 0,e 1,e 2],
    ![-e 0,0,Complex.I*e 2,-Complex.I*e 1],
    ![-e 1,-Complex.I*e 2,0,Complex.I*e 0],
    ![-e 2,Complex.I*e 1,-Complex.I*e 0,0]]

def lorentzSign (i : Ix) : ℝ := if i=0 then -1 else 1
def orthoMetric (i j : Ix) : ℝ := if i=j then lorentzSign i else 0
def realTwo (Z : Two) (i j : Ix) : ℝ := (Z i j).re

def HermitianStress (P Q : Two) (b c : Ix) : ℝ :=
  ∑ i, lorentzSign i * (P b i*star (Q c i)).re

def realTwoContraction (P Q : Two) (b c : Ix) : ℝ :=
  ∑ i, lorentzSign i * realTwo P b i * realTwo Q c i

def realFullContraction (P Q : Two) : ℝ :=
  ∑ i, ∑ j, lorentzSign i*lorentzSign j*realTwo P i j*realTwo Q i j

set_option maxHeartbeats 1600000 in
theorem actual_opposite_eigenspaces_wedge (e h : Electric) :
    wedge22 (antiSelfDual e) (selfDual h)=0 := by
  funext a i j k
  fin_cases a <;> fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp [wedge22,selfDual,antiSelfDual] <;> ring

set_option maxHeartbeats 1300000 in
theorem actual_Hermitian_stress_polarized (e h : Electric) (b c : Ix) :
    HermitianStress (selfDual e) (selfDual h) b c =
      realTwoContraction (selfDual e) (selfDual h) b c+
        realTwoContraction (selfDual h) (selfDual e) b c-
          realFullContraction (selfDual e) (selfDual h)/2*orthoMetric b c := by
  fin_cases b <;> fin_cases c <;>
    simp [HermitianStress,realTwoContraction,realFullContraction,realTwo,selfDual,lorentzSign,
      orthoMetric,Fin.sum_univ_succ,Complex.mul_re,Complex.mul_im,
      Complex.neg_re,Complex.neg_im] <;> ring

theorem actual_Hermitian_stress_symm (e h : Electric) (b c : Ix) :
    HermitianStress (selfDual e) (selfDual h) b c =
      HermitianStress (selfDual h) (selfDual e) b c := by
  rw [actual_Hermitian_stress_polarized, actual_Hermitian_stress_polarized]
  have hEq : realFullContraction (selfDual e) (selfDual h)=
      realFullContraction (selfDual h) (selfDual e) := by
    unfold realFullContraction
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [hEq]
  ring

#print axioms actual_opposite_eigenspaces_wedge
#print axioms actual_Hermitian_stress_polarized
#print axioms actual_Hermitian_stress_symm

end
end EMClassification.Tod3.StationaryTransform
