import TOD2_WEDGE_TRUE_GAP_PRICE_R3

open Set Filter Function
open scoped Topology
namespace EMClassification
noncomputable section

/-- The two true graph tangent/conormal operators are paid by the
same affine chart and the same real height slopes. Their differences
lose no second derivative and no coordinate surrogate. -/
theorem horizon_true_wedge_graph_row_norms_and_slopes
    (L : (ℝ × SpaceModel) ≃L[ℝ] SpaceTimeModel) (p q : SpaceModel →L[ℝ] ℝ) :
    ‖normWedgeTangentMap L p‖ ≤ ‖L.toContinuousLinearMap‖*(‖p‖+1) ∧
    ‖normWedgeConormalMap L p‖ ≤ ‖L.symm.toContinuousLinearMap‖*(‖p‖+1) ∧
    ‖normWedgeTangentMap L p-normWedgeTangentMap L q‖ ≤ ‖L.toContinuousLinearMap‖*‖p-q‖ ∧
    ‖normWedgeConormalMap L p-normWedgeConormalMap L q‖ ≤ ‖L.symm.toContinuousLinearMap‖*‖p-q‖ := by
  let l := L.toContinuousLinearMap
  let l' := L.symm.toContinuousLinearMap
  have ht (v : SpaceModel) : ‖(p v,v)‖ ≤ (‖p‖+1)*‖v‖ := by
    rw [Prod.norm_def,max_le_iff,add_mul,one_mul]
    exact ⟨(p.le_opNorm v).trans (le_add_of_nonneg_right (norm_nonneg _)),
      le_add_of_nonneg_left (mul_nonneg (norm_nonneg _) (norm_nonneg _))⟩
  have hn (v : ℝ × SpaceModel) : ‖v.1-p v.2‖ ≤ (‖p‖+1)*‖v‖ := by
    have hi : ‖v.1‖ ≤ ‖v‖ := le_max_left .. 
    have hj : ‖v.2‖ ≤ ‖v‖ := le_max_right ..
    have h₁ := ((p.le_opNorm v.2).trans (mul_le_mul_of_nonneg_left hj (norm_nonneg p)))
    have h₂ := norm_sub_le v.1 (p v.2)
    rw [add_mul,one_mul]
    linarith only [hi,h₁,h₂]
  refine ⟨?_,?_,?_,?_⟩
  · apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro v
    change ‖l (p v,v)‖ ≤ ‖l‖*(‖p‖+1)*‖v‖
    exact (l.le_opNorm (p v,v)).trans (by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (ht v) (norm_nonneg l))
  · apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro v
    change ‖(l' v).1-p (l' v).2‖ ≤ ‖l'‖*(‖p‖+1)*‖v‖
    exact (hn (l' v)).trans (by
      rw [mul_comm ‖l'‖ (‖p‖+1),mul_assoc]
      exact mul_le_mul_of_nonneg_left (l'.le_opNorm v) (by positivity))
  · apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro v
    change ‖l (p v,v)-l (q v,v)‖ ≤ ‖l‖*‖p-q‖*‖v‖
    have h : (p v,v)-(q v,v) = ((p-q) v,0) := by
      exact Prod.ext rfl (sub_self v)
    rw [←map_sub,h,mul_assoc]
    have h' : ‖((p-q) v,(0:SpaceModel))‖ ≤ ‖p-q‖*‖v‖ := by
      rw [Prod.norm_def,norm_zero,max_eq_left (norm_nonneg _)]
      exact (p-q).le_opNorm v
    exact (l.le_opNorm _).trans (mul_le_mul_of_nonneg_left h' (norm_nonneg l))
  · apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro v
    change ‖((l' v).1-p (l' v).2)-((l' v).1-q (l' v).2)‖ ≤ ‖l'‖*‖p-q‖*‖v‖
    have h : ((l' v).1-p (l' v).2)-((l' v).1-q (l' v).2) = -((p-q) (l' v).2) := by
      rw [sub_apply]
      ring
    rw [h,norm_neg,mul_comm ‖l'‖ ‖p-q‖,mul_assoc]
    have hz : ‖(l' v).2‖ ≤ ‖l'‖*‖v‖ := (le_max_right .. : ‖(l' v).2‖ ≤ ‖l' v‖).trans (l'.le_opNorm v)
    exact ((p-q).le_opNorm _).trans (mul_le_mul_of_nonneg_left hz (norm_nonneg _))

end
end EMClassification
#print axioms EMClassification.horizon_true_wedge_graph_row_norms_and_slopes
