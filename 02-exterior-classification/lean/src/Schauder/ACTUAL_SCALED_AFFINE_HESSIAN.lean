import TOD4_SCHAUDER_ACTUAL_AFFINE_CONTRACTION

/-! The radius and frame in the actual normalized principal
equation are the exact radius and frame of the coordinate
map and its transformed weak Hessian. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Metric Matrix
open scoped Topology BigOperators ContDiff
noncomputable section

theorem actualGraph_scaled_inverse_pair
    (L K : Matrix Ix3 Ix3 ℝ) (lk : L*K=1) (kl : K*L=1) (r : ℝ) (hr : r≠0) :
    (r • L)*(r⁻¹ • K)=1 ∧ (r⁻¹ • K)*(r • L)=1 := by
  constructor
  · rw [Matrix.smul_mul,Matrix.mul_smul,lk,smul_smul,mul_inv_cancel₀ hr,one_smul]
  · rw [Matrix.smul_mul,Matrix.mul_smul,kl,smul_smul,inv_mul_cancel₀ hr,one_smul]

theorem actualGraph_scaled_real_affine_is_same_map
    (L K : Matrix Ix3 Ix3 ℝ) (lk : L*K=1) (kl : K*L=1) (r : ℝ) (hr : r≠0) :
    let p := actualGraph_scaled_inverse_pair L K lk kl r hr
    let E := actualGraphMatrixCoordinateEquiv (r • L) (r⁻¹ • K) p.1 p.2
    let E₀ := actualGraphMatrixCoordinateEquiv L K lk kl
    (∀ y,E y=r • E₀ y) ∧ ∀ i j,E (endUnitAxis i) j=r*L j i := by
  intro p E E₀
  refine ⟨?_,fun i j=>actualGraph_matrixCoordinateEquiv_axis (r • L) (r⁻¹ • K) p.1 p.2 j i⟩
  intro y
  apply PiLp.ext
  intro i
  change (∑ j,(r*L i j)*y j)=r*(∑ j,L i j*y j)
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem actualGraph_scaled_same_weak_Hessian_slots
    (L W : Matrix Ix3 Ix3 ℝ) (r : ℝ) (i j : Ix3) :
    (∑ k : Ix3,r*L k j*(∑ l : Ix3,r*L l i*W l k))=
      (r^2 • (L.transpose*W*L)) i j := by
  change (∑ k : Ix3,r*L k j*(∑ l : Ix3,r*L l i*W l k))=
    r^2*((L.transpose*W*L) i j)
  rw [Matrix.mul_apply,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [Matrix.mul_apply,Finset.mul_sum,Finset.sum_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l _
  rw [Matrix.transpose_apply]
  ring

theorem actualGraph_scaled_same_original_principal_equation
    (L K A W : Matrix Ix3 Ix3 ℝ) (lk : L*K=1) (r src : ℝ)
    (eq : actualGraphMatrixPair A W=src) :
    let A' := K*A*K.transpose
    let W' : Matrix Ix3 Ix3 ℝ := fun i j=>∑ k : Ix3,r*L k j*(∑ l : Ix3,r*L l i*W l k)
    actualGraphMatrixPair A' W'=r^2*src := by
  intro A' W'
  have e : W'=r^2 • (L.transpose*W*L) := by
    ext i j
    exact actualGraph_scaled_same_weak_Hessian_slots L W r i j
  rw [e,←eq]
  exact actualGraph_same_affine_principal_Hessian_contraction A W L K lk r

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGraph_scaled_inverse_pair
#print axioms EMClassification.Tod4.actualGraph_scaled_real_affine_is_same_map
#print axioms EMClassification.Tod4.actualGraph_scaled_same_weak_Hessian_slots
#print axioms EMClassification.Tod4.actualGraph_scaled_same_original_principal_equation
