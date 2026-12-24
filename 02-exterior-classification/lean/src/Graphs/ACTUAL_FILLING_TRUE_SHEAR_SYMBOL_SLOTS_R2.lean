import TOD4_GRAPH_ACTUAL_ADAPTED_SYMBOL_INDUCED_INVERSE_R4
import integration_tod3.StationaryRankMetricInverse

/-! Actual adapted-time shear of the written maximal graph.
The same original g and p determine the new inverse slots,
not an independently chosen positive graph principal matrix. -/
namespace EMClassification.Tod4
open Set Function Matrix
open EMClassification.Tod3.StationaryTransform
open scoped BigOperators
noncomputable section

def actualFillingGraphTimeDirection : V4 := fun i=>if i=0 then 1 else 0
def actualFillingGraphSlopeCovector (p : Ix3→ℝ) : V4 := Fin.cases 0 p
def actualFillingGraphShearedMetric (G : R4) (p : Ix3→ℝ) : R4 :=
  actualRankMetric G actualFillingGraphTimeDirection (actualFillingGraphSlopeCovector p) 1

theorem actualFilling_graph_shear_pressure_no_rescale
    (G : R4) (p : Ix3→ℝ) (g : IsUnit G.det) :
    (actualFillingGraphShearedMetric G p).det=G.det ∧
      (actualFillingGraphShearedMetric G p)⁻¹=
        actualRankB actualFillingGraphTimeDirection (actualFillingGraphSlopeCovector p)*
          G⁻¹*(actualRankB actualFillingGraphTimeDirection (actualFillingGraphSlopeCovector p)).transpose := by
  have h : (∑ i : Ix4,actualFillingGraphTimeDirection i*actualFillingGraphSlopeCovector p i)=1-1 := by
    simp [actualFillingGraphTimeDirection,actualFillingGraphSlopeCovector]
  refine ⟨?_,?_⟩
  · simpa only [actualFillingGraphShearedMetric,one_pow,one_mul] using
      actual_rank_metric_det G actualFillingGraphTimeDirection (actualFillingGraphSlopeCovector p) 1 one_ne_zero h
  · simpa only [actualFillingGraphShearedMetric,inv_one,one_smul] using
      actual_rank_metric_inverse_explicit G actualFillingGraphTimeDirection
        (actualFillingGraphSlopeCovector p) 1 one_ne_zero g h

theorem actualFilling_graph_shear_inverse_matrix_read
    (Q : R4) (p : Ix3→ℝ) (i j : Ix4) :
    let T := actualFillingGraphTimeDirection
    let w := actualFillingGraphSlopeCovector p
    (actualRankB T w*Q*(actualRankB T w).transpose) i j=
      Q i j-T i*(∑ k,w k*Q k j)-(∑ k,Q i k*w k)*T j+
        T i*(∑ k,∑ l,w l*Q l k*w k)*T j := by
  intro T w
  let B := actualRankB T w
  have L (a b : Ix4) : (B*Q) a b=Q a b-T a*(∑ k,w k*Q k b) := by
    change ((1-rankTerm T w)*Q) a b=_
    rw [sub_mul,one_mul,Matrix.sub_apply]
    congr 1
    simp only [Matrix.mul_apply,rankTerm_slot,Finset.mul_sum,mul_assoc]
  have R (a b : Ix4) : (B*Q*B.transpose) a b=(B*Q) a b-(∑ k,(B*Q) a k*w k)*T b := by
    change (B*Q*(1-rankTerm T w).transpose) a b=_
    rw [Matrix.transpose_sub,Matrix.transpose_one,mul_sub,mul_one,Matrix.sub_apply]
    congr 1
    simp only [Matrix.mul_apply,Matrix.transpose_apply,rankTerm_slot,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro z _
    ring
  rw [R,L]
  have W :
      (∑ k,(B*Q) i k*w k)=
        (∑ k,Q i k*w k)-T i*(∑ k,∑ l,w l*Q l k*w k) := by
    simp_rw [L,sub_mul,Finset.sum_sub_distrib]
    congr 1
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [mul_assoc,Finset.sum_mul]
  rw [W]
  ring

theorem actualFilling_actual_graph_shear_inverse_physical_slots
    (G : R4) (p : Ix3→ℝ) (d : IsUnit G.det) (sym : (G⁻¹).transpose=G⁻¹) :
    let Q := G⁻¹
    let K := (actualFillingGraphShearedMetric G p)⁻¹
    K 0 0=Q 0 0-2*(∑ j : Ix3,Q 0 j.succ*p j)+
      (∑ i : Ix3,∑ j : Ix3,Q i.succ j.succ*p i*p j) ∧
    (∀ i : Ix3,K i.succ 0=Q i.succ 0-∑ j : Ix3,Q i.succ j.succ*p j) ∧
    (∀ i j : Ix3,K i.succ j.succ=Q i.succ j.succ) := by
  intro Q K
  have E (i j : Ix4) := actualFilling_graph_shear_inverse_matrix_read Q p i j
  have S (i j : Ix4) : Q j i=Q i j := congrArg (fun A : R4=>A i j) sym
  have R : K=actualRankB actualFillingGraphTimeDirection (actualFillingGraphSlopeCovector p)*
    Q*(actualRankB actualFillingGraphTimeDirection (actualFillingGraphSlopeCovector p)).transpose :=
    (actualFilling_graph_shear_pressure_no_rescale G p d).2
  let T := actualFillingGraphTimeDirection
  let w := actualFillingGraphSlopeCovector p
  have t0 : T 0=1 := rfl
  have ts (k : Ix3) : T k.succ=0 := by simp [T,actualFillingGraphTimeDirection]
  have w0 : w 0=0 := rfl
  have ws (k : Ix3) : w k.succ=p k := rfl
  have E' (i j : Ix4) : K i j=
      Q i j-T i*(∑ k,w k*Q k j)-(∑ k,Q i k*w k)*T j+
        T i*(∑ k,∑ l,w l*Q l k*w k)*T j := by
    rw [R]
    exact E i j
  have LU (i : Ix4) : (∑ k,w k*Q k i)=(∑ k : Ix3,p k*Q k.succ i) := by
    rw [Fin.sum_univ_succ]
    simp only [w0,zero_mul,zero_add,ws]
  have RU (i : Ix4) : (∑ k,Q i k*w k)=(∑ k : Ix3,Q i k.succ*p k) := by
    rw [Fin.sum_univ_succ]
    simp only [w0,mul_zero,zero_add,ws]
  have U : (∑ k,∑ l,w l*Q l k*w k)=(∑ k : Ix3,∑ l : Ix3,p l*Q l.succ k.succ*p k) := by
    rw [Fin.sum_univ_succ]
    simp only [w0,mul_zero,Finset.sum_const_zero,zero_add]
    apply Finset.sum_congr rfl
    intro k _
    rw [Fin.sum_univ_succ]
    simp only [w0,zero_mul,zero_add,ws]
  refine ⟨?_,?_,?_⟩
  · rw [E',t0,LU,RU,U]
    simp only [one_mul,mul_one]
    have A : (∑ k : Ix3,p k*Q k.succ 0)=(∑ j : Ix3,Q 0 j.succ*p j) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [S 0 j.succ,mul_comm]
    have B : (∑ k : Ix3,∑ l : Ix3,p l*Q l.succ k.succ*p k)=
      (∑ i : Ix3,∑ j : Ix3,Q i.succ j.succ*p i*p j) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro i _
      apply Finset.sum_congr rfl; intro j _
      ring
    rw [A,B]
    ring
  · intro i
    rw [E',ts,t0,RU]
    ring
  · intro i j
    rw [E',ts,ts]
    ring

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualFilling_graph_shear_pressure_no_rescale
#print axioms EMClassification.Tod4.actualFilling_graph_shear_inverse_matrix_read
#print axioms EMClassification.Tod4.actualFilling_actual_graph_shear_inverse_physical_slots
