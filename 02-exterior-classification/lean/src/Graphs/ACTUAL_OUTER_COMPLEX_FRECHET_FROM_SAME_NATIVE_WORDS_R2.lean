import TOD4_GRAPH_ACTUAL_NATIVE_MULTILINEAR_PRICE_FROM_CARTESIAN_WORDS_R4
import TOD4_GRAPH_ACTUAL_OUTER_NATIVE_PARAMETER_FINITE_SLOT_ITERATED_JETS_R2
import integration_tod3.RestActualQuantitativeErnstComplex

open Set Filter Function Metric
open scoped Topology ContDiff BigOperators
namespace EMClassification.Tod4
open EMClassification.Tod3.RestHarmonic
noncomputable section

/-- Real differentiability of the same complex physical field is
priced using its true real and imaginary Fréchet slots. -/
theorem actualOuter_same_complex_Frechet_jet_from_two_real_slots
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E→ℂ) (x : E) (k : ℕ) (C : ContDiffAt ℝ ∞ f x)
    (A B : ℝ) (A0 : 0≤A) (B0 : 0≤B)
    (R : ‖iteratedFDeriv ℝ k (fun y=>(f y).re) x‖≤A)
    (I : ‖iteratedFDeriv ℝ k (fun y=>(f y).im) x‖≤B) :
    ‖iteratedFDeriv ℝ k f x‖≤A+B := by
  apply ContinuousMultilinearMap.opNorm_le_bound (add_nonneg A0 B0)
  intro v
  have re := Complex.reCLM.iteratedFDeriv_comp_left C (i:=k) (by simp)
  have im := Complex.imCLM.iteratedFDeriv_comp_left C (i:=k) (by simp)
  have r := congrArg (fun T : E[×k]→L[ℝ]ℝ=>T v) re
  have i := congrArg (fun T : E[×k]→L[ℝ]ℝ=>T v) im
  change iteratedFDeriv ℝ k (fun y=>(f y).re) x v=(iteratedFDeriv ℝ k f x v).re at r
  change iteratedFDeriv ℝ k (fun y=>(f y).im) x v=(iteratedFDeriv ℝ k f x v).im at i
  have nr := ((iteratedFDeriv ℝ k (fun y=>(f y).re) x).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right R (by positivity))
  have ni := ((iteratedFDeriv ℝ k (fun y=>(f y).im) x).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right I (by positivity))
  rw [Real.norm_eq_abs,r] at nr
  rw [Real.norm_eq_abs,i] at ni
  rw [add_mul]
  exact rest_actual_log_complex_from_two_real_reads _ _ _ nr ni

/-- The same actual normed complex jets of the normalized Ernst
components cost only their true real Cartesian words. -/
theorem actualOuter_same_complex_annular_Frechet_jet_from_true_cartesian_words
    (U : Set SpaceModel) (Uo : IsOpen U) (f : SpaceModel→ℂ)
    (FC : ContDiffOn ℝ ∞ f U) (k : ℕ) (x : SpaceModel) (X : x∈U)
    (K : ℝ) (K0 : 0≤K)
    (re : ∀ I : List Ix3,I.length=k→|restTrueCartesianIterated I (fun x=>(f x).re) x|≤K)
    (im : ∀ I : List Ix3,I.length=k→|restTrueCartesianIterated I (fun x=>(f x).im) x|≤K) :
    ‖iteratedFDeriv ℝ k f x‖≤2*(3:ℝ)^k*K := by
  have Re : ContDiffOn ℝ ∞ (fun x=>(f x).re) U := Complex.reCLM.contDiff.comp_contDiffOn FC
  have Im : ContDiffOn ℝ ∞ (fun x=>(f x).im) U := Complex.imCLM.contDiff.comp_contDiffOn FC
  have R := actualOuter_native_iterated_jet_norm_from_original_cartesian_words U Uo _ Re k x X K K0 re
  have I := actualOuter_native_iterated_jet_norm_from_original_cartesian_words U Uo _ Im k x X K K0 im
  have Q := actualOuter_same_complex_Frechet_jet_from_two_real_slots f x k
    (FC.contDiffAt (Uo.mem_nhds X)) _ _ (by positivity) (by positivity) R I
  exact Q.trans_eq (by ring)

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualOuter_same_complex_Frechet_jet_from_two_real_slots
#print axioms EMClassification.Tod4.actualOuter_same_complex_annular_Frechet_jet_from_true_cartesian_words
