import TOD4_GRAPH_ACTUAL_OUTER_S0_SAME_REGISTERED_SHIFT_R7

open Set Filter Function Matrix
open scoped Topology ContDiff BigOperators
namespace EMClassification.Tod4
noncomputable section

/-- The lapse norm identity and the same represented covariant
shift determine N from the actual pressure. This does not use
asymptotic estimates or divide by any putative limiting charge. -/
theorem actualS0_original_lapse_is_same_weak_graph_pressure
    (h : Matrix Ix3 Ix3 ℝ) (V v X : Ix3→ℝ) (Λ w N : ℝ)
    (Λ0 : 0<Λ) (w0 : 0<w) (N0 : 0<N)
    (Xeq : X=(-(Λ*w^2)) • v)
    (Xcov : h *ᵥ X=(-Λ) • V)
    (K : (X ⬝ᵥ (h *ᵥ X))-N^2= -Λ^2)
    (pressure : (1-V ⬝ᵥ v)*w^2=1) :
    N=Λ*w := by
  have Q : X ⬝ᵥ (h *ᵥ X)=Λ^2*w^2*(V ⬝ᵥ v) := by
    rw [Xcov,Xeq]
    simp only [dotProduct,Pi.smul_apply,smul_eq_mul,Fin.sum_univ_three]
    ring
  have J : N^2=(Λ*w)^2 := by
    rw [Q] at K
    linear_combination -K-Λ^2*pressure
  have D : (N-Λ*w)*(N+Λ*w)=0 := by linear_combination J
  exact sub_eq_zero.mp ((mul_eq_zero.mp D).resolve_right (add_pos N0 (mul_pos Λ0 w0)).ne')

theorem actualS0_true_horizontal_shift_and_lapse_same_graph
    (h G : Matrix Ix3 Ix3 ℝ) (V X : Ix3→ℝ) (Λ w N : ℝ)
    (h0 : IsUnit h.det) (G0 : IsUnit G.det)
    (Λ0 : 0<Λ) (w0 : 0<w) (N0 : 0<N)
    (metric : ∀ i j,h i j=G i j-V i*V j)
    (shiftCov : h *ᵥ X=(-Λ) • V) (K : (X ⬝ᵥ (h *ᵥ X))-N^2= -Λ^2)
    (pressure : (1-V ⬝ᵥ (G⁻¹ *ᵥ V))*w^2=1) :
    let v := G⁻¹ *ᵥ V
    G *ᵥ v=V ∧ X=(-(Λ*w^2)) • v ∧ N=Λ*w := by
  intro v
  have R : G *ᵥ v=V := by rw [show v=G⁻¹ *ᵥ V from rfl,Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ G0,Matrix.one_mulVec]
  have Xeq := actualS0_true_horizontal_shift_vector_from_covariant_rank_one h G V v X Λ w h0
    R metric shiftCov pressure
  exact ⟨R,Xeq,actualS0_original_lapse_is_same_weak_graph_pressure h V v X Λ w N
    Λ0 w0 N0 Xeq shiftCov K pressure⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS0_original_lapse_is_same_weak_graph_pressure
#print axioms EMClassification.Tod4.actualS0_true_horizontal_shift_and_lapse_same_graph