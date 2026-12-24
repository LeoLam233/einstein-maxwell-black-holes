import TOD4_GRAPH_ACTUAL_TILTED_SAME_H_K_LAPSE_SMOOTH
import TOD4_GRAPH_FACE_ACTUAL_RINDLER_RADIAL_JET_R2

open Set Filter Function
open scoped Topology ContDiff
namespace EMClassification.Tod4
noncomputable section

/-- The corotating test derivative uses the same stationary
height and the same induced physical normal. Subtract the
actual tangent graph row from the actual future vertical; the
coefficient left on the stationary vector is the derivative.
The sign uses the lapse only on the graph, not in the core. -/
theorem actualGraph_same_positive_stationary_lapse_pays_true_corotating_root_vertical_derivative
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (h : E→ℝ) (j : ℝ→E) (t : ℝ) (w : E)
    (J : HasDerivAt j w t) (H : DifferentiableAt ℝ h (j t))
    (B : (ℝ×E)→L[ℝ](ℝ×E)→L[ℝ]ℝ) (n : ℝ×E)
    (normal : ∀ e : E,B n (fderiv ℝ h (j t) e,e)=0)
    (stationary : B n (1,0)<0) (corotating : B n (1,w)<0) :
    let d := 1-fderiv ℝ h (j t) w
    0<d ∧ HasDerivAt (fun s=>s-h (j s)) d t := by
  intro d
  have col : (1,w)=d • ((1,0):ℝ×E)+(fderiv ℝ h (j t) w,w) := by
    apply Prod.ext
    · change (1:ℝ)=d*1+fderiv ℝ h (j t) w
      dsimp only [d]
      ring
    · simp
  have val : B n (1,w)=d*B n (1,0) := by
    rw [col,map_add,map_smul,normal,add_zero,smul_eq_mul]
  have d0 : 0<d := by
    by_contra! bad
    exact corotating.not_ge (val.symm ▸ mul_nonneg_of_nonpos_of_nonpos bad stationary.le)
  exact ⟨d0,(hasDerivAt_id t).sub (H.hasFDerivAt.comp_hasDerivAt t J)⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualGraph_same_positive_stationary_lapse_pays_true_corotating_root_vertical_derivative
