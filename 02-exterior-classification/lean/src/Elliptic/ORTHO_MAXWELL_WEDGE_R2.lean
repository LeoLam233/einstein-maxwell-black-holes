import MODEL_FOUNDATION_R3
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! The four actual Maxwell stress wedge components in a time-first
orthonormal Lorentz frame. T is arbitrary (it is not used as the time
leg). The starred field has slots (B,-E). -/
namespace EMClassification.Tod4
open scoped BigOperators
noncomputable section

def orthoEM2 (E B : Fin 3 → ℝ) : Matrix Ix4 Ix4 ℝ :=
  ![![0,E 0,E 1,E 2],
    ![-E 0,0,B 2,-B 1],
    ![-E 1,-B 2,0,B 0],
    ![-E 2,B 1,-B 0,0]]

def lorentzDiagonal (i : Ix4) : ℝ := if i = 0 then -1 else 1

def orthoEMStress (E B : Fin 3 → ℝ) (i j : Ix4) : ℝ :=
  let F := orthoEM2 E B
  (∑ a : Ix4, lorentzDiagonal a * F i a * F j a) -
  (if i=j then lorentzDiagonal i else 0)/4 *
    (∑ a : Ix4, ∑ b : Ix4, lorentzDiagonal a * lorentzDiagonal b * (F a b)^2)

def orthoRicciOne (E B : Fin 3 → ℝ) (T : Ix4 → ℝ) (a : Ix4) : ℝ :=
  2 * ∑ b : Ix4, T b * orthoEMStress E B b a

def orthoComplexField (E B : Fin 3 → ℝ) (i j : Ix4) : ℂ :=
  (orthoEM2 E B i j : ℂ) +
    Complex.I * (orthoEM2 B (fun j => -E j) i j : ℂ)

def orthoWedgeStress (E B : Fin 3 → ℝ) (T : Ix4 → ℝ) (i j k : Ix4) : ℂ :=
  let F := orthoComplexField E B
  let A := fun i => ∑ a : Ix4, (T a : ℂ) * star (F a i)
  A i * F j k + A j * F k i + A k * F i j

set_option maxHeartbeats 1100000 in
set_option linter.unusedSimpArgs false in
set_option linter.unnecessarySeqFocus false in
theorem orthoMaxwell_wedge_reads_ricci (E B : Fin 3 → ℝ) (T : Ix4 → ℝ) :
    orthoWedgeStress E B T 0 1 2 = -Complex.I * (orthoRicciOne E B T 3 : ℂ) ∧
    orthoWedgeStress E B T 0 1 3 =  Complex.I * (orthoRicciOne E B T 2 : ℂ) ∧
    orthoWedgeStress E B T 0 2 3 = -Complex.I * (orthoRicciOne E B T 1 : ℂ) ∧
    orthoWedgeStress E B T 1 2 3 = -Complex.I * (orthoRicciOne E B T 0 : ℂ) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> apply Complex.ext <;>
    norm_num [orthoWedgeStress, orthoComplexField, orthoEM2, orthoRicciOne, orthoEMStress,
      lorentzDiagonal, pow_two, Fin.sum_univ_succ, Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.neg_re, Complex.neg_im,
      Complex.I_re, Complex.I_im, Complex.star_def, Complex.conj_re, Complex.conj_im] <;> ring

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.orthoMaxwell_wedge_reads_ricci
