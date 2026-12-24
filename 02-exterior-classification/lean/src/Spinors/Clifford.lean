import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! C30R L4835–4861 and L4900–4921: actual skew-Hermitian Clifford
matrices on the complex two-spinor, in a positive ordered orthonormal
frame. No positivity or nonvanishing requirement on the tested spinor. -/
namespace EMClassification.Tod3.SpinClifford

open scoped BigOperators
noncomputable section

abbrev Spin := Fin 2 → ℂ
abbrev Tangent := Fin 3 → ℝ

def cl (i : Fin 3) (z : Spin) : Spin :=
  if i = 0 then ![Complex.I * z 1, Complex.I * z 0]
  else if i = 1 then ![z 1, -z 0]
  else ![Complex.I * z 0, -Complex.I * z 1]

def clV (v : Tangent) (z : Spin) : Spin :=
  (v 0 : ℂ) • cl 0 z + (v 1 : ℂ) • cl 1 z + (v 2 : ℂ) • cl 2 z

/-- The real part of the complex Hermitian pairing. -/
def hRe (z w : Spin) : ℝ :=
  (z 0).re * (w 0).re + (z 0).im * (w 0).im +
    ((z 1).re * (w 1).re + (z 1).im * (w 1).im)

def sqSpin (z : Spin) : ℝ := hRe z z
def dot (v w : Tangent) : ℝ := v 0 * w 0 + v 1 * w 1 + v 2 * w 2

macro "spin_components" : tactic =>
  `(tactic| simp [clV, cl, hRe, sqSpin, dot, Pi.add_apply, Pi.smul_apply,
    Pi.neg_apply, Matrix.vecHead, Matrix.vecTail, smul_eq_mul, Complex.add_re, Complex.add_im, Complex.neg_re,
    Complex.neg_im, Complex.mul_re, Complex.mul_im, Fin.sum_univ_succ] <;> ring)

theorem basis_clifford_relation (i j : Fin 3) (z : Spin) :
    cl i (cl j z) + cl j (cl i z) =
      (if i = j then (-2 : ℂ) else 0) • z := by
  funext k
  fin_cases i <;> fin_cases j <;> fin_cases k <;> apply Complex.ext <;> spin_components

theorem clifford_skew (i : Fin 3) (z w : Spin) :
    hRe (cl i z) w = -hRe z (cl i w) := by
  fin_cases i <;> spin_components

theorem clifford_square (v : Tangent) (z : Spin) :
    clV v (clV v z) = -(dot v v : ℂ) • z := by
  funext k
  fin_cases k <;> apply Complex.ext <;> spin_components

theorem paired_clifford_norm (v : Tangent) (z : Spin) :
    sqSpin (clV v z) = dot v v * sqSpin z := by spin_components

def diracJet (dz : Fin 3 → Spin) : Spin := cl 0 (dz 0) + cl 1 (dz 1) + cl 2 (dz 2)

def energyCorrection (v : Tangent) (z : Spin) (i : Fin 3) : Spin :=
  (3 * (v i : ℂ)) • z + cl i (clV v z)

def normJet (z : Spin) (dz : Fin 3 → Spin) : Tangent := fun i => 2*hRe (dz i) z

def diracCurrent (z : Spin) (dz : Fin 3 → Spin) : Tangent :=
  fun i => hRe (cl i (diracJet dz)) z

theorem energy_clifford_square (v : Tangent) (z : Spin) :
    (∑ i : Fin 3, sqSpin (energyCorrection v z i)) = 6 * sqSpin z * dot v v := by
  simp only [energyCorrection]
  spin_components

theorem energy_clifford_cross (v : Tangent) (z : Spin) (dz : Fin 3 → Spin) :
    (∑ i : Fin 3, hRe (dz i) (energyCorrection v z i)) =
      3/2 * dot v (normJet z dz) + dot v (diracCurrent z dz) := by
  simp only [energyCorrection, dot, normJet, diracCurrent, diracJet]
  spin_components

/-- At the ordinary positive frame, the actual connection change contracts
to the first line of the conformal spin formula (no conformal factors
have yet been pulled back). -/
theorem spin_conformal_connection (du V : Tangent) (z : Spin) :
    (∑ i : Fin 3, ∑ j : Fin 3,
      (((du i * V j - V i * du j) / 4 : ℝ) : ℂ) • cl i (cl j z)) =
      (-1/2 : ℂ) • (clV V (clV du z) + (dot V du : ℂ) • z) := by
  funext k
  fin_cases k <;> apply Complex.ext <;>
     simp only [Finset.sum_apply] <;>
     spin_components

/-- Exact contribution of spin curvature to the Lichnerowicz identity
in a normal Ricci-diagonal frame. The scalar curvature is twice the
sum of the sectional curvatures in these three planes. -/
theorem spin_curvature_trace (k₀₁ k₀₂ k₁₂ : ℝ) (z : Spin) :
    cl 0 (cl 1 ((-(k₀₁ : ℂ)/2) • cl 0 (cl 1 z))) +
    cl 0 (cl 2 ((-(k₀₂ : ℂ)/2) • cl 0 (cl 2 z))) +
    cl 1 (cl 2 ((-(k₁₂ : ℂ)/2) • cl 1 (cl 2 z))) =
    ((2 * (k₀₁ + k₀₂ + k₁₂) / 4 : ℝ) : ℂ) • z := by
  funext k
  fin_cases k <;> apply Complex.ext <;> spin_components

#print axioms basis_clifford_relation
#print axioms clifford_skew
#print axioms clifford_square
#print axioms paired_clifford_norm
#print axioms energy_clifford_square
#print axioms energy_clifford_cross
#print axioms spin_conformal_connection
#print axioms spin_curvature_trace

end
end EMClassification.Tod3.SpinClifford
