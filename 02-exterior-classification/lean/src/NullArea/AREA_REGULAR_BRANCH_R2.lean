import DOC_ACTUAL_FLOWBOX_SMOOTH_INVERSE
import NULL_AREA_GRAPH_DERIV_FUBINI_R2

open Set Filter Function
open scoped Topology ContDiff
namespace EMClassification
noncomputable section

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A regular projected ray map gives a genuine smooth inverse branch
and hence a smooth written height. The inverse is defined on an open
base neighborhood; later the height need only coincide with the true
graph on the measured regular piece. -/
theorem rayFlux_regular_projection_branch {f : E → F} {x : E}
    {Df : E ≃L[ℝ] F} (hf : ContDiffAt ℝ (1+1) f x)
    (hDf : HasFDerivAt f Df.toContinuousLinearMap x)
    {h : E → ℝ} (hh : ContDiffAt ℝ (1+1) h x) :
    ∃ e : OpenPartialHomeomorph E F, x ∈ e.source ∧ f x ∈ e.target ∧
      (e : E → F) = f ∧ ContDiffAt ℝ (1+1) (h ∘ e.symm) (f x) := by
  let e := hf.toOpenPartialHomeomorph f hDf (by norm_num)
  have hs : x ∈ e.source := hf.mem_toOpenPartialHomeomorph_source hDf (by norm_num)
  have ht : f x ∈ e.target := hf.image_mem_toOpenPartialHomeomorph_target hDf (by norm_num)
  have he : (e : E → F) = f := hf.toOpenPartialHomeomorph_coe hDf (by norm_num)
  have hl : e.symm (f x) = x := by
    rw [← congrFun he x]
    exact e.left_inv hs
  have hinv : ContDiffAt ℝ (1+1) e.symm (f x) := by
    apply e.contDiffAt_symm ht
    · rw [hl,he]
      exact hDf
    · rw [hl,he]
      exact hf
  exact ⟨e,hs,ht,he,(hl.symm ▸ hh).comp _ hinv⟩

end
end EMClassification
#print axioms EMClassification.rayFlux_regular_projection_branch
