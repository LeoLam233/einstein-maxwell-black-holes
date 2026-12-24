import integration_tod3.SpinLichnerowiczJet
import integration_tod3.SpinActualParallelSpinNorm

/-! C30R L4840–50 without choosing a Ricci-diagonal frame. The
pair symmetry of the true Riemann tensor makes cross-plane Clifford
terms cancel in the full contraction. Each diagonal plane has the
original sign R_{ijij}=-κ_{ij}. -/
namespace EMClassification.Tod3.SpinClifford
noncomputable section

theorem actual_spin_pair_symmetric_curvature_trace
    (R : Fin 3→Fin 3→ℝ) (sym : ∀ i j,R i j=R j i) (z : Spin) :
    cl 0 (cl 1 (writtenSpinConnection (R 0) z))+
      cl 0 (cl 2 (writtenSpinConnection (R 1) z))+
      cl 1 (cl 2 (writtenSpinConnection (R 2) z))=
      ((-(R 0 0+R 1 1+R 2 2)/2 : ℝ):ℂ) • z := by
  funext a
  fin_cases a <;> apply Complex.ext <;>
    simp only [writtenSpinConnection,←sym 0 1,←sym 0 2,←sym 1 2] <;> spin_components

theorem actual_spin_normal_frame_Lichnerowicz_pair_symmetric
    (z : Spin) (N : SecondSpinJet) (R : Fin 3→Fin 3→ℝ)
    (sym : ∀ i j,R i j=R j i)
    (h₀₁ : N 0 1-N 1 0=writtenSpinConnection (R 0) z)
    (h₀₂ : N 0 2-N 2 0=writtenSpinConnection (R 1) z)
    (h₁₂ : N 1 2-N 2 1=writtenSpinConnection (R 2) z) :
    diracSquaredAt N=roughAt N+((-(R 0 0+R 1 1+R 2 2)/2 : ℝ):ℂ) • z := by
  rw [actual_Dsquare_commutator,h₀₁,h₀₂,h₁₂,actual_spin_pair_symmetric_curvature_trace R sym]

theorem actual_spin_normal_frame_scalar_current_pair_symmetric
    (z : Spin) (dz : Fin 3→Spin) (N : SecondSpinJet) (R : Fin 3→Fin 3→ℝ)
    (sym : ∀ i j,R i j=R j i)
    (h₀₁ : N 0 1-N 1 0=writtenSpinConnection (R 0) z)
    (h₀₂ : N 0 2-N 2 0=writtenSpinConnection (R 1) z)
    (h₁₂ : N 1 2-N 2 1=writtenSpinConnection (R 2) z) :
    -(R 0 0+R 1 1+R 2 2)*sqSpin z =
      2*(sqSpin (diracJet dz)-gradSquaredAt dz)+lapNormAt z dz N+2*divCurrentAt z dz N := by
  have h := actual_spin_normal_frame_Lichnerowicz_pair_symmetric z N R sym h₀₁ h₀₂ h₁₂
  have scale : hRe (diracSquaredAt N) z =
      hRe (roughAt N) z-(R 0 0+R 1 1+R 2 2)/2*sqSpin z := by
    rw [h]
    spin_components
  linarith only [actual_lapNorm_split z dz N,actual_divCurrent_split z dz N,scale]

#print axioms actual_spin_pair_symmetric_curvature_trace
#print axioms actual_spin_normal_frame_Lichnerowicz_pair_symmetric
#print axioms actual_spin_normal_frame_scalar_current_pair_symmetric
end
end EMClassification.Tod3.SpinClifford
