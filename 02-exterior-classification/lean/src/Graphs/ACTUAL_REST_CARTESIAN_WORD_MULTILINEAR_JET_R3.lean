import TOD4_GRAPH_ACTUAL_OUTER_SAME_HEIGHT_DILATION_WORDS_R2
import integration_tod3.RestActualRepeatedCartesianAffine

open Set Filter Function
open scoped Topology BigOperators ContDiff
namespace EMClassification.Tod4
noncomputable section

/-- The differentiated words in the actual harmonic end are literally
the evaluations of the genuine iterated Fréchet derivative on the same
Cartesian axes. -/
theorem actualOuter_actual_cartesian_word_reads_multilinear_jet
    (O : Set SpaceModel) (Oo : IsOpen O) (f : SpaceModel→ℝ)
    (F : ContDiffOn ℝ ∞ f O) (n : ℕ) (a : Fin n→Ix3) (x : SpaceModel) (X : x∈O) :
    iteratedFDeriv ℝ n f x (fun j=>endUnitAxis (a j))=
      actualGraphIteratedAxisDerivative (List.ofFn a) f x := by
  induction n generalizing x with
  | zero => simp [iteratedFDeriv_zero_apply,actualGraphIteratedAxisDerivative]
  | succ n ih =>
    have FF : ContDiffAt ℝ (n+1:ℕ) f x :=
      (F.contDiffAt (Oo.mem_nhds X)).of_le (by simp)
    have J := FF.differentiableAt_iteratedFDeriv (m:=n) (Nat.cast_lt.2 n.lt_succ_self)
    rw [J.iteratedFDeriv_succ_apply_left',List.ofFn_succ,actualGraphIteratedAxisDerivative]
    have E : (fun y=>iteratedFDeriv ℝ n f y (Fin.tail (fun j=>endUnitAxis (a j))))=ᶠ[𝓝 x]
        actualGraphIteratedAxisDerivative (List.ofFn (Fin.tail a)) f :=
      (show ∀ᶠ y in 𝓝 x,y∈O from Oo.mem_nhds X).mono (fun y Y=>ih (Fin.tail a) y Y)
    rw [E.fderiv_eq]
    rfl

theorem actualOuter_rest_original_cartesian_words_are_same_words
    (f : SpaceModel→ℝ) (I : List Ix3) :
    EMClassification.Tod3.RestHarmonic.restTrueCartesianIterated I f=
      actualGraphIteratedAxisDerivative I f := by
  induction I with
  | nil => rfl
  | cons i I ih =>
    change graphDir (endUnitAxis i) (EMClassification.Tod3.RestHarmonic.restTrueCartesianIterated I f)=
      graphDir (endUnitAxis i) (actualGraphIteratedAxisDerivative I f)
    rw [ih]

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualOuter_actual_cartesian_word_reads_multilinear_jet
#print axioms EMClassification.Tod4.actualOuter_rest_original_cartesian_words_are_same_words
