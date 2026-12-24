import integration_tod3.SpinActualDiracSquareJets

/-! Exact divergence-form chart square of the actual written Dirac
symbol. The coefficient in the scalar divergence part is the Gram
matrix of the very same inverse-frame columns. All first-order
remainder terms are read from genuine first jets of the field and
connection; the mixed Hessian uses the same smooth test. -/
namespace EMClassification.Tod3.SpinClifford
open SpinWeak SpinCompactness
open scoped ContDiff BigOperators
noncomputable section

def spinMatOfCovector (v : Tangent) : SpinMat :=
  ![![Complex.I*(v 2:ℂ),(v 1:ℂ)+Complex.I*(v 0:ℂ)],
    ![-(v 1:ℂ)+Complex.I*(v 0:ℂ),-Complex.I*(v 2:ℂ)]]

theorem spinMatOfCovector_read (v : Tangent) (z : Spin) :
    spinMatrixApply (spinMatOfCovector v) z=clV v z := by
  funext j
  fin_cases j <;> apply Complex.ext <;>
    simp only [spinMatrixApply,spinMatOfCovector,Fin.sum_univ_succ] <;> spin_components

def actualFrameDiracMatrix (V : Fin 3→CubePoint→Tangent) (i : Fin 3) (x : CubePoint) : SpinMat :=
  spinMatOfCovector (V i x)

theorem actualFrameDiracMatrix_smooth (V : Fin 3→CubePoint→Tangent)
    (hV : ∀ i j,ContDiff ℝ ∞ (fun x=>V i x j)) (i : Fin 3) (r s : Fin 2) :
    ContDiff ℝ ∞ (fun x=>actualFrameDiracMatrix V i x r s) := by
  have v (k : Fin 3) : ContDiff ℝ ∞ (fun x=>(V i x k:ℂ)) := Complex.ofRealCLM.contDiff.comp (hV i k)
  fin_cases r <;> fin_cases s
  · change ContDiff ℝ ∞ (fun x=>Complex.I*(V i x 2:ℂ))
    exact contDiff_const.mul (v 2)
  · change ContDiff ℝ ∞ (fun x=>(V i x 1:ℂ)+Complex.I*(V i x 0:ℂ))
    exact (v 1).add (contDiff_const.mul (v 0))
  · change ContDiff ℝ ∞ (fun x=>-(V i x 1:ℂ)+Complex.I*(V i x 0:ℂ))
    exact (v 1).neg.add (contDiff_const.mul (v 0))
  · change ContDiff ℝ ∞ (fun x=>-Complex.I*(V i x 2:ℂ))
    exact contDiff_const.mul (v 2)

def writtenSpinInverseGram (V : Fin 3→CubePoint→Tangent) (i j : Fin 3) (x : CubePoint) : ℝ :=
  dot (V i x) (V j x)

theorem writtenSpinInverseGram_smooth (V : Fin 3→CubePoint→Tangent)
    (hV : ∀ i j,ContDiff ℝ ∞ (fun x=>V i x j)) (i j : Fin 3) :
    ContDiff ℝ ∞ (writtenSpinInverseGram V i j) := by
  change ContDiff ℝ ∞ (fun x=>V i x 0*V j x 0+V i x 1*V j x 1+V i x 2*V j x 2)
  exact (((hV i 0).mul (hV j 0)).add ((hV i 1).mul (hV j 1))).add ((hV i 2).mul (hV j 2))

def writtenSpinDivergenceScalar (V : Fin 3→CubePoint→Tangent)
    (z : CubePoint→Spin) (x : CubePoint) : Spin :=
  fun a=>∑ i,∑ j,complexDir i (fun y=>(writtenSpinInverseGram V i j y:ℂ)*
    writtenSpinPartial j z y a) x

def writtenSpinInverseGramDrift (V : Fin 3→CubePoint→Tangent)
    (z : CubePoint→Spin) (x : CubePoint) : Spin :=
  fun a=>∑ i,∑ j,complexDir i (fun y=>(writtenSpinInverseGram V i j y:ℂ)) x*writtenSpinPartial j z x a

theorem written_spin_divergence_actual_principal
    (V : Fin 3→CubePoint→Tangent) (z : CubePoint→Spin)
    (hV : ∀ i j,ContDiff ℝ ∞ (fun x=>V i x j))
    (hz : ∀ b,ContDiff ℝ ∞ (fun y=>z y b)) (x : CubePoint) :
    writtenSpinDivergenceScalar V z x =
      actualSpinScalarPrincipal (fun i=>V i x) (fun i j=>writtenSpinPartial i (writtenSpinPartial j z) x)+
        writtenSpinInverseGramDrift V z x := by
  funext a
  have H (i j : Fin 3) := complexDir_mul i
    (Complex.ofRealCLM.contDiff.comp (writtenSpinInverseGram_smooth V hV i j))
    (complexDir_smooth _ (hz a) j) x
  simp only [writtenSpinDivergenceScalar,actualSpinScalarPrincipal,writtenSpinInverseGramDrift,
    Pi.add_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  calc
    _ = ∑ i,∑ j,(complexDir i (fun y=>(writtenSpinInverseGram V i j y:ℂ)) x * writtenSpinPartial j z x a
        +(writtenSpinInverseGram V i j x:ℂ)*writtenSpinPartial i (writtenSpinPartial j z) x a) :=
      Finset.sum_congr rfl (fun i _=>Finset.sum_congr rfl (fun j _=>H i j))
    _=_ := by
      simp only [Finset.sum_add_distrib,writtenSpinInverseGram]
      exact add_comm _ _

set_option maxHeartbeats 1600000 in
theorem written_spin_dirac_square_divergence
    (V : Fin 3→CubePoint→Tangent) (B : CubePoint→SpinMat) (z : CubePoint→Spin)
    (hV : ∀ i j,ContDiff ℝ ∞ (fun x=>V i x j))
    (hB : ∀ a b,ContDiff ℝ ∞ (fun y=>B y a b))
    (hz : ∀ b,ContDiff ℝ ∞ (fun y=>z y b)) (x : CubePoint) :
    let A := actualFrameDiracMatrix V
    writtenSpinDirac A B (writtenSpinDirac A B z) x =
      -writtenSpinDivergenceScalar V z x+
        (writtenSpinDiracLowerSquared A B z x+writtenSpinInverseGramDrift V z x) := by
  let A := actualFrameDiracMatrix V
  let N := fun i j=>writtenSpinPartial i (writtenSpinPartial j z) x
  have hA (i : Fin 3) (a b : Fin 2) : ContDiff ℝ ∞ (fun y=>A i y a b) :=
    actualFrameDiracMatrix_smooth V hV i a b
  have NH (i j : Fin 3) : N i j=N j i := by
    funext b
    exact written_spin_mixed_symm (fun y=>z y b) x ((hz b).contDiffAt.of_le (by simp)) i j
  have e (i : Fin 3) (w : Spin) : spinMatrixApply (A i x) w=clV (V i x) w :=
    spinMatOfCovector_read _ _
  change writtenSpinDirac A B (writtenSpinDirac A B z) x=_
  rw [written_spin_dirac_square_actual_jet A B z hA hB hz]
  simp_rw [e]
  change actualSpinPrincipalSquare (fun i=>V i x) N+writtenSpinDiracLowerSquared A B z x=_
  rw [actual_spin_dirac_square_scalar_principal _ _ NH,
    written_spin_divergence_actual_principal V z hV hz]
  abel

#print axioms spinMatOfCovector_read
#print axioms written_spin_dirac_square_divergence
end
end EMClassification.Tod3.SpinClifford
