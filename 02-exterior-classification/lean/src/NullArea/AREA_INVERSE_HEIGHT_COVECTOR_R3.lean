import NULL_AREA_REGULAR_BRANCH_R2
import NULL_AREA_FLUX_COVECTOR_R3

open Set Filter Function
open scoped Topology ContDiff
namespace EMClassification

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The geometric null pairing kills every vector tangent to a regular
inverse height branch. Its exact normalization therefore reads the
signed graph covector in the original timelike vertical. -/
theorem rayFlux_inverse_height_covector {q : E → ℝ} {f : E → F}
    {x : E} {g : F → E} {Dh : E →L[ℝ] ℝ} {Df : E ≃L[ℝ] F}
    (hq : HasFDerivAt q Dh x) (hx : g (f x) = x)
    (hg : HasFDerivAt g Df.symm.toContinuousLinearMap (f x))
    (pair : ℝ × F →L[ℝ] ℝ)
    (horth : ∀ w, pair (Dh w,Df w) = 0)
    (hvert : pair (1,0) ≠ 0) (v : ℝ × F) :
    pair v / pair (1,0) = v.1 - fderiv ℝ (q ∘ g) (f x) v.2 := by
  have hq' : HasFDerivAt q Dh (g (f x)) := hx.symm ▸ hq
  have ht := hq'.comp (f x) hg
  rw [ht.fderiv]
  refine nullFlux_covector_graph _ pair (fun w => ?_) hvert v
  change pair (Dh (Df.symm w),w) = 0
  simpa only [ContinuousLinearEquiv.apply_symm_apply] using horth (Df.symm w)

end EMClassification
#print axioms EMClassification.rayFlux_inverse_height_covector
