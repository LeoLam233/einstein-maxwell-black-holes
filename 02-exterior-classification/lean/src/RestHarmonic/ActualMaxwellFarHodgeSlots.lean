import integration_tod3.RestActualHarmonicMetricDoubledRate
import integration_tod3.RestActualMaxwellLowerDivergence
import TOD4_LORENTZ_HODGE_SQUARE_R6

/-! The real magnetic slots read the same true Hodge star.
In the actual sufficiently remote near-flat chart, solving the
six alternation slots using this reading is uniformly bounded. -/
namespace EMClassification.Tod3.RestHarmonic
open Filter Set Tod4 Tod4.LeviTable
open scoped Topology BigOperators
noncomputable section
set_option autoImplicit false

theorem rest_actual_Hodge_cyclic_time_slots
    (g F : Cov2) (x : SpaceTimeModel) (hF : ∀ i j,F x i j= -F x j i) :
    let ρ := Real.sqrt (-(g x).det)
    hodgeTwo g F x 0 1=ρ*raiseTwo g F x 2 3 ∧
    hodgeTwo g F x 0 2=ρ*raiseTwo g F x 3 1 ∧
    hodgeTwo g F x 0 3=ρ*raiseTwo g F x 1 2 := by
  let R := raiseTwo g F x
  have H (i j : Ix4) : R i j= -R j i := rest_actual_raised_two_skew g F x hF i j
  change hodgeTwo g F x 0 1=Real.sqrt (-(g x).det)*R 2 3 ∧
    hodgeTwo g F x 0 2=Real.sqrt (-(g x).det)*R 3 1 ∧
    hodgeTwo g F x 0 3=Real.sqrt (-(g x).det)*R 1 2
  refine ⟨?_,?_,?_⟩
  · change (Real.sqrt (-(g x).det)/2)*(∑ a : Ix4,∑ b : Ix4,leviCivita 0 1 a b*R a b)=_
    norm_num [Fin.sum_univ_succ,eps_eq01,eps_eq02,eps_eq03,eps_eq12,eps_eq13,eps_eq23,
      eps0123,eps0132,H 3 2]
    ring
  · change (Real.sqrt (-(g x).det)/2)*(∑ a : Ix4,∑ b : Ix4,leviCivita 0 2 a b*R a b)=_
    norm_num [Fin.sum_univ_succ,eps_eq01,eps_eq02,eps_eq03,eps_eq12,eps_eq13,eps_eq23,
      eps0213,eps0231,H 1 3]
    ring
  · change (Real.sqrt (-(g x).det)/2)*(∑ a : Ix4,∑ b : Ix4,leviCivita 0 3 a b*R a b)=_
    norm_num [Fin.sum_univ_succ,eps_eq01,eps_eq02,eps_eq03,eps_eq12,eps_eq13,eps_eq23,
      eps0312,eps0321,H 2 1]
    ring

def restMaxwellAllSlotSize (F : Matrix Ix4 Ix4 ℝ) : ℝ :=
  ∑ a : Ix4,∑ b : Ix4,|F a b|

theorem rest_Maxwell_matrix_product_in_total_slot_size
    (A F B : Matrix Ix4 Ix4 ℝ) (α β : ℝ)
    (hA : ∀ a b,|A a b|≤α) (hB : ∀ a b,|B a b|≤β) (i j : Ix4) :
    |(A*F*B.transpose) i j|≤α*β*restMaxwellAllSlotSize F := by
  let T (a b : Ix4) := A i a*F a b*B j b
  have E : (A*F*B.transpose) i j=∑ a : Ix4,∑ b : Ix4,T a b := by
    simp only [Matrix.mul_apply,Matrix.transpose_apply,Finset.sum_mul]
    rw [Finset.sum_comm]
  rw [E]
  have p (a b : Ix4) : |T a b|≤α*β*|F a b| :=
    (rest_abs_mul_three _ _ _ _ _ _ (hA i a) (le_refl |F a b|) (hB j b)).trans_eq (by ring)
  have A1 (a : Ix4) : |∑ b : Ix4,T a b|≤∑ b : Ix4,|T a b| := by
    simpa only [Real.norm_eq_abs] using norm_sum_le (s:=Finset.univ) (T a)
  have A2 : |∑ (a : Ix4),∑ b : Ix4,T a b|≤∑ a : Ix4,|∑ b : Ix4,T a b| := by
    simpa only [Real.norm_eq_abs] using norm_sum_le (s:=Finset.univ) (fun a=>∑ b : Ix4,T a b)
  calc
    _≤∑ a : Ix4,∑ b : Ix4,|T a b| := A2.trans (Finset.sum_le_sum (fun a _=>A1 a))
    _≤∑ a : Ix4,∑ b : Ix4,α*β*|F a b| :=
      Finset.sum_le_sum (fun a _=>Finset.sum_le_sum (fun b _=>p a b))
    _=_ := by unfold restMaxwellAllSlotSize; simp only [Finset.mul_sum]

theorem rest_actual_Maxwell_raised_minus_flat_price
    (g F : Cov2) (x : SpaceTimeModel) (K ε : ℝ)
    (hQ : ∀ a b,|restWrittenMetricInv g x a b|≤K)
    (hD : ∀ a b,|restWrittenMetricInv g x a b-originalRestFlatMetric a b|≤ε)
    (i j : Ix4) :
    |raiseTwo g F x i j-(originalRestFlatMetric*F x*originalRestFlatMetric.transpose) i j|≤
      ε*(K+1)*restMaxwellAllSlotSize (F x) := by
  let Q : Matrix Ix4 Ix4 ℝ := (g x)⁻¹
  let M := originalRestFlatMetric
  let G := F x
  have H : Q*G*Q.transpose-M*G*M.transpose=
      (Q-M)*G*Q.transpose+M*G*(Q-M).transpose := by
    rw [Matrix.transpose_sub,mul_sub,sub_mul,sub_mul]
    abel
  have E := congrArg (fun A : Matrix Ix4 Ix4 ℝ=>A i j) H
  rw [raiseTwo_matrix_product]
  change |(Q*G*Q.transpose-M*G*M.transpose) i j|≤_
  rw [E,Matrix.add_apply]
  have p := rest_Maxwell_matrix_product_in_total_slot_size (Q-M) G Q ε K hD hQ i j
  have j := rest_Maxwell_matrix_product_in_total_slot_size M G (Q-M) 1 ε rest_original_flat_slot_price hD i j
  exact ((abs_add_le ..).trans (add_le_add p j)).trans_eq (by ring)

theorem rest_flat_raised_spatial_same_slot (F : Matrix Ix4 Ix4 ℝ) (i j : Ix3) :
    (originalRestFlatMetric*F*originalRestFlatMetric.transpose) i.succ j.succ=F i.succ j.succ := by
  unfold originalRestFlatMetric
  rw [Matrix.diagonal_transpose,Matrix.mul_diagonal,Matrix.diagonal_mul]
  fin_cases i <;> fin_cases j <;> norm_num [Fin.succ]

#print axioms rest_actual_Hodge_cyclic_time_slots
#print axioms rest_actual_Maxwell_raised_minus_flat_price
#print axioms rest_flat_raised_spatial_same_slot
end
end EMClassification.Tod3.RestHarmonic
