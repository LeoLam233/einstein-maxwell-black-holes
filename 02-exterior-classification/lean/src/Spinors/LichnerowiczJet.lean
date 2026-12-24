import integration_tod3.SpinParallelActual
import Mathlib.Tactic.Linarith

/-! C30R L4838–4850 and L4911–4915. True first/second spin jets in
one normal oriented frame. The curvature commutator is consumed as
the same jet's mixed-derivative commutator, not an unrelated scalar
Lichnerowicz premise. -/
namespace EMClassification.Tod3.SpinClifford

open scoped BigOperators

noncomputable section

abbrev SecondSpinJet := Fin 3 → Fin 3 → Spin

def roughAt (N : SecondSpinJet) : Spin := -(N 0 0+N 1 1+N 2 2)
def diracSquaredAt (N : SecondSpinJet) : Spin := diracJet (fun i => diracJet (N i))
def gradSquaredAt (dz : Fin 3→Spin) : ℝ := ∑ i,sqSpin (dz i)

def lapNormAt (z : Spin) (dz : Fin 3→Spin) (N : SecondSpinJet) : ℝ :=
  ∑ i, (2*hRe (N i i) z+2*sqSpin (dz i))

def divCurrentAt (z : Spin) (dz : Fin 3→Spin) (N : SecondSpinJet) : ℝ :=
  ∑ i, (hRe (cl i (diracJet (N i))) z+hRe (cl i (diracJet dz)) (dz i))

theorem actual_Dsquare_commutator (N : SecondSpinJet) :
    diracSquaredAt N = roughAt N+
      (cl 0 (cl 1 (N 0 1-N 1 0))+cl 0 (cl 2 (N 0 2-N 2 0))+
        cl 1 (cl 2 (N 1 2-N 2 1))) := by
  unfold diracSquaredAt roughAt diracJet
  funext i
  fin_cases i <;> apply Complex.ext <;>
    simp <;> spin_components

theorem actual_normal_frame_Lichnerowicz (z : Spin) (N : SecondSpinJet) (k₀₁ k₀₂ k₁₂ : ℝ)
    (h₀₁ : N 0 1-N 1 0=(-(k₀₁ : ℂ)/2) • cl 0 (cl 1 z))
    (h₀₂ : N 0 2-N 2 0=(-(k₀₂ : ℂ)/2) • cl 0 (cl 2 z))
    (h₁₂ : N 1 2-N 2 1=(-(k₁₂ : ℂ)/2) • cl 1 (cl 2 z)) :
    diracSquaredAt N = roughAt N+((2*(k₀₁+k₀₂+k₁₂)/4 : ℝ):ℂ) • z := by
  rw [actual_Dsquare_commutator,h₀₁,h₀₂,h₁₂,spin_curvature_trace]

theorem actual_lapNorm_split (z : Spin) (dz : Fin 3→Spin) (N : SecondSpinJet) :
    lapNormAt z dz N=-2*hRe (roughAt N) z+2*gradSquaredAt dz := by
  unfold lapNormAt roughAt gradSquaredAt
  spin_components

theorem actual_divCurrent_split (z : Spin) (dz : Fin 3→Spin) (N : SecondSpinJet) :
    divCurrentAt z dz N=hRe (diracSquaredAt N) z-sqSpin (diracJet dz) := by
  unfold divCurrentAt diracSquaredAt diracJet
  spin_components

theorem actual_normal_frame_Einstein_spin_current (z : Spin) (dz : Fin 3→Spin)
    (N : SecondSpinJet) (k₀₁ k₀₂ k₁₂ : ℝ)
    (h₀₁ : N 0 1-N 1 0=(-(k₀₁ : ℂ)/2) • cl 0 (cl 1 z))
    (h₀₂ : N 0 2-N 2 0=(-(k₀₂ : ℂ)/2) • cl 0 (cl 2 z))
    (h₁₂ : N 1 2-N 2 1=(-(k₁₂ : ℂ)/2) • cl 1 (cl 2 z)) :
    (k₀₁+k₀₂+k₁₂)*sqSpin z =
      2*(sqSpin (diracJet dz)-gradSquaredAt dz)+lapNormAt z dz N+2*divCurrentAt z dz N := by
  have h := actual_normal_frame_Lichnerowicz z N k₀₁ k₀₂ k₁₂ h₀₁ h₀₂ h₁₂
  have scale : hRe (diracSquaredAt N) z =
      hRe (roughAt N) z+(k₀₁+k₀₂+k₁₂)/2*sqSpin z := by
    rw [h]
    spin_components
  linarith only [actual_lapNorm_split z dz N,actual_divCurrent_split z dz N,scale]

#print axioms actual_Dsquare_commutator
#print axioms actual_normal_frame_Lichnerowicz
#print axioms actual_lapNorm_split
#print axioms actual_divCurrent_split
#print axioms actual_normal_frame_Einstein_spin_current

end
end EMClassification.Tod3.SpinClifford
