import TOD4_GRAPH_ACTUAL_OUTER_SAME_ZETA_LOG_GRADIENT_R9

open Set Filter Function
open scoped Topology
namespace EMClassification.Tod4
noncomputable section

/-- The exact differentiated pressure has the genuine logarithmic
Cartesian price needed by the original flat Laplacian. Only the
true σ and the same actual q are differentiated. -/
theorem actualOuter_original_zeta_log_gradient_pays_same_first_weight
    (σ q : SpaceModel→ℝ) (x : SpaceModel) (i : Ix3)
    (S : DifferentiableAt ℝ σ x) (Q : DifferentiableAt ℝ q x)
    (s : (1/8:ℝ)≤σ x) (dq : q x≤1/2)
    (r W A B : ℝ) (r0 : 0<r) (W1 : 1≤W) (A0 : 0≤A) (B0 : 0≤B)
    (pσ : |normCutSpatialPartial σ x i|≤A*W/r^2)
    (pq : |normCutSpatialPartial q x i|≤B/r^2) :
    let ζ := fun y=>σ y/Real.sqrt (1-q y)
    |normCutSpatialPartial ζ x i/ζ x|≤(8*A+B)*W/r^2 := by
  intro ζ
  have s0 : 0<σ x := lt_of_lt_of_le (by norm_num) s
  have q0 : 0<1-q x := by linarith only [dq]
  have q1 : 1≤2*(1-q x) := by linarith only [dq]
  have h := actualGraph_outer_same_zeta_log_gradient_read σ q x i s0 q0 S Q
  change normCutSpatialPartial ζ x i/ζ x =
    normCutSpatialPartial σ x i/σ x+normCutSpatialPartial q x i/(2*(1-q x)) at h
  rw [h]
  apply (abs_add_le _ _).trans
  rw [abs_div,abs_div,abs_of_pos s0,abs_of_pos (mul_pos (by norm_num) q0)]
  have l : |normCutSpatialPartial σ x i|/(σ x)≤(8*A)*W/r^2 := by
    calc
      _≤(A*W/r^2)/(σ x) := div_le_div_of_nonneg_right pσ s0.le
      _≤(A*W/r^2)/(1/8:ℝ) :=
        div_le_div_of_nonneg_left (by positivity) (by norm_num) s
      _=_ := by ring
  have u : |normCutSpatialPartial q x i|/(2*(1-q x))≤B*W/r^2 := by
    calc
      _≤(B/r^2)/(2*(1-q x)) := div_le_div_of_nonneg_right pq (by positivity)
      _≤(B/r^2)/1 := div_le_div_of_nonneg_left (by positivity) zero_lt_one q1
      _≤_ := by rw [div_one]; exact div_le_div_of_nonneg_right (le_mul_of_one_le_right B0 W1) (sq_nonneg _)
  rw [show (8*A+B)*W/r^2=(8*A)*W/r^2+B*W/r^2 by ring]
  exact add_le_add l u

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualOuter_original_zeta_log_gradient_pays_same_first_weight