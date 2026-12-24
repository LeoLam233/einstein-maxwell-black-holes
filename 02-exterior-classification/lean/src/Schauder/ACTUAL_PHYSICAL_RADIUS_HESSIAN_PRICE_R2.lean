import TOD4_SCHAUDER_ACTUAL_CLASSICAL_LOCAL_AFFINE_HESSIAN
import TOD4_SCHAUDER_ACTUAL_SPATIAL_NORMALIZATION_R2

/-! Both directions of the real Hessian scale in the same written
physical coordinates. The factor r² and the two inverse frame
slots are explicit, allowing the normalized small coefficient to
be absorbed uniformly in the original fixed buffer. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Metric Matrix TopologicalSpace
open scoped Topology BigOperators ContDiff
noncomputable section

theorem actualGraph_classical_hessian_physical_scale
    (u : SpaceModel→ℝ) (O : Opens SpaceModel) (uC : ContDiffOn ℝ 2 u O)
    (z : SpaceModel) (L : SpaceModel→L[ℝ]SpaceModel) (x : SpaceModel) (r : ℝ)
    (hx : z+r • L x∈O) :
    let a := fun y=>z+r • L y
    let M : Matrix Ix3 Ix3 ℝ := fun k i=>L (endUnitAxis i) k
    (show Matrix Ix3 Ix3 ℝ from graphCoreHessian (u∘a) x)=
      r^2 • (M.transpose*(show Matrix Ix3 Ix3 ℝ from graphCoreHessian u (a x))*M) := by
  intro a M
  ext i j
  have T := actualGraph_classical_local_composed_affine_Hessian u O uC z (r • L) x i j hx
  have T' : graphCoreHessian (u∘a) x i j=
      ((r • M).transpose*(show Matrix Ix3 Ix3 ℝ from graphCoreHessian u (a x))*(r • M)) i j := T
  rw [T',Matrix.transpose_smul,Matrix.smul_mul,Matrix.mul_smul,Matrix.smul_mul]
  simp only [Matrix.smul_apply,smul_eq_mul]
  ring

theorem actualGraph_same_affine_scaled_Hessian_prices
    (r ML MK B W₀ : ℝ) (r₀ : 0<r) (ML₀ : 0≤ML) (MK₀ : 0≤MK) (B₀ : 0≤B) (W₀p : 0≤W₀)
    (L K H H' : Matrix Ix3 Ix3 ℝ)
    (lk : L*K=1)
    (l : ∀ i j,|L i j|≤ML) (k : ∀ i j,|K i j|≤MK)
    (h : ∀ i j,|H i j|≤B) (h' : ∀ i j,|H' i j|≤W₀)
    (eq : H'=r^2 • (L.transpose*H*L)) :
    (∀ i j,|H' i j|≤9*ML^2*r^2*B) ∧ ∀ i j,r^2*|H i j|≤9*MK^2*W₀ := by
  refine ⟨fun i j=>?_,fun i j=>?_⟩
  · rw [eq]
    change |r^2*(L.transpose*H*L) i j|≤_
    rw [abs_mul,abs_of_nonneg (sq_nonneg r)]
    have p := mul_le_mul_of_nonneg_left
      (actualGraph_normalized_spatial_congruence_price H L B ML B₀ ML₀ h l i j) (sq_nonneg r)
    exact p.trans_eq (by ring)
  · have e : K.transpose*H'*K=r^2 • H := by
      rw [eq,Matrix.mul_smul,Matrix.smul_mul]
      have T : K.transpose*(L.transpose*H*L)*K=((L*K).transpose)*H*(L*K) := by
        rw [Matrix.transpose_mul]
        noncomm_ring
      rw [T,lk,Matrix.transpose_one,Matrix.one_mul,Matrix.mul_one]
    have T := actualGraph_normalized_spatial_congruence_price H' K W₀ MK W₀p MK₀ h' k i j
    rw [e] at T
    change |r^2*H i j|≤_ at T
    simpa only [abs_mul,abs_of_nonneg (pow_pos r₀ _).le] using T

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGraph_classical_hessian_physical_scale
#print axioms EMClassification.Tod4.actualGraph_same_affine_scaled_Hessian_prices
