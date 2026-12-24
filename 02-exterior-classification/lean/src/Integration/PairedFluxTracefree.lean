import integration_tod3.PairedFluxChartSquares
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! C30R L4700–4712 (and the original contact estimate): in the
same oriented physical orthonormal frame, a trace-free second
fundamental form loses only 2/3 on contraction with X. -/
namespace EMClassification.Tod3.PairedGeometry

open scoped BigOperators

noncomputable section

abbrev M3 := Fin 3→Fin 3→ℝ

def matrixDot (A B : M3) : ℝ := ∑ i, ∑ j, A i j*B i j
def matrixSq (A : M3) : ℝ := matrixDot A A
def matrixAt (A : M3) (x : V3) : V3 := fun i => ∑ j, A i j*x j

def tracefreeDyad (x y : V3) : M3 :=
  fun i j => (y i*x j+x i*y j)/2 - (if i=j then dot3 x y/3 else 0)

theorem matrixSq_nonneg (A : M3) : 0 ≤ matrixSq A := by
  unfold matrixSq matrixDot
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mul_self_nonneg _

theorem matrix_cauchy (A B : M3) : (matrixDot A B)^2 ≤ matrixSq A*matrixSq B := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin 3×Fin 3))
    (fun i => A i.1 i.2) (fun i => B i.1 i.2)
  simpa only [matrixDot,matrixSq,Fintype.sum_prod_type,pow_two] using h

theorem tracefreeDyad_sq (x y : V3) :
    matrixSq (tracefreeDyad x y) = sq3 x*sq3 y/2+(dot3 x y)^2/6 := by
  simp [matrixSq,matrixDot,tracefreeDyad,sq3,dot3,Fin.sum_univ_succ]
  ring

theorem exact_symmetric_tracefree_pairing (K : M3) (x y : V3)
    (symm : ∀ i j,K i j=K j i) (tr : K 0 0+K 1 1+K 2 2=0) :
    matrixDot K (tracefreeDyad x y) = dot3 (matrixAt K x) y := by
  simp [matrixDot,tracefreeDyad,dot3,matrixAt,Fin.sum_univ_succ]
  have s01 := symm 0 1
  have s02 := symm 0 2
  have s12 := symm 1 2
  rw [←s01,←s02,←s12]
  linear_combination -(x 0*y 0+x 1*y 1+x 2*y 2)/3*tr

theorem source_tracefree_shift_norm (K : M3) (x : V3)
    (symm : ∀ i j,K i j=K j i) (tr : K 0 0+K 1 1+K 2 2=0) :
    sq3 (matrixAt K x) ≤ (2/3)*matrixSq K*sq3 x := by
  let y := matrixAt K x
  have hx : (dot3 x y)^2 ≤ sq3 x*sq3 y := by
    rw [←sub_nonneg,←cross3_Lagrange]
    exact norm_sq3_nonneg _
  have h₀ := matrix_cauchy K (tracefreeDyad x y)
  rw [exact_symmetric_tracefree_pairing K x y symm tr] at h₀
  change (sq3 y)^2≤_ at h₀
  have h₁ : matrixSq (tracefreeDyad x y)≤(2/3)*sq3 x*sq3 y := by
    rw [tracefreeDyad_sq]
    linarith only [hx]
  have h := h₀.trans (mul_le_mul_of_nonneg_left h₁ (matrixSq_nonneg K))
  change sq3 y ≤ _
  rcases (norm_sq3_nonneg y).eq_or_lt with hz|hy
  · rw [←hz]
    exact mul_nonneg (mul_nonneg (by norm_num) (matrixSq_nonneg K)) (norm_sq3_nonneg x)
  · by_contra! bad
    have hb := mul_lt_mul_of_pos_right bad hy
    nlinarith only [hb,h]

#print axioms matrix_cauchy
#print axioms tracefreeDyad_sq
#print axioms exact_symmetric_tracefree_pairing
#print axioms source_tracefree_shift_norm

end
end EMClassification.Tod3.PairedGeometry
