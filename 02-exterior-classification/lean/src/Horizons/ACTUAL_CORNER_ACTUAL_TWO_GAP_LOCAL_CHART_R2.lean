import TOD6_HORIZON_ACTUAL_CORNER_TWO_GAPS_LINEAR_BIJECTIVE
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

open Set Filter Function
open scoped Topology ContDiff
namespace EMClassification
noncomputable section
variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

/-- The actual two height gaps themselves are the local coordinates.
This IFT preserves the transversal and supplies genuine local
quadrant coordinates after restriction to the closed actual side. -/
theorem original_corner_actual_two_gap_local_chart
    (P Q : (Y × ℝ) → ℝ) (y : (Y × ℝ) × ℝ)
    (hP : ContDiffAt ℝ ∞ P y.1) (hQ : ContDiffAt ℝ ∞ Q y.1)
    (hGap : fderiv ℝ P y.1 (0,1)-fderiv ℝ Q y.1 (0,1) ≠ 0) :
    ∃ E : OpenPartialHomeomorph ((Y × ℝ) × ℝ) (Y × (ℝ × ℝ)),
      y ∈ E.source ∧
      (∀ w, E w = (w.1.1,(w.2-Q w.1,P w.1-w.2))) ∧
      ContDiffAt ℝ ∞ E.symm (E y) := by
  let X := (Y × ℝ) × ℝ
  let Z := Y × (ℝ × ℝ)
  let F : X → Z := fun w => (w.1.1,(w.2-Q w.1,P w.1-w.2))
  let p := fderiv ℝ P y.1
  let q := fderiv ℝ Q y.1
  have hBij := original_corner_exact_two_gaps_derivative_bijective p q hGap
  let T := ContinuousLinearEquiv.ofBijective (originalCornerTwoGapsLinear p q)
    (LinearMap.ker_eq_bot.mpr hBij.1) (LinearMap.range_eq_top.mpr hBij.2)
  have hF : ContDiffAt ℝ ∞ F y :=
    (contDiffAt_fst.comp _ contDiffAt_fst).prodMk
      ((contDiffAt_snd.sub (hQ.comp y contDiffAt_fst)).prodMk
        ((hP.comp y contDiffAt_fst).sub contDiffAt_snd))
  have hP' := (hP.differentiableAt (by simp)).hasFDerivAt.comp y
    (ContinuousLinearMap.fst ℝ (Y × ℝ) ℝ).hasFDerivAt
  have hQ' := (hQ.differentiableAt (by simp)).hasFDerivAt.comp y
    (ContinuousLinearMap.fst ℝ (Y × ℝ) ℝ).hasFDerivAt
  have hD : HasFDerivAt F T.toContinuousLinearMap y :=
    (((ContinuousLinearMap.fst ℝ Y ℝ).comp (ContinuousLinearMap.fst ℝ (Y × ℝ) ℝ)).hasFDerivAt).prodMk
      ((((ContinuousLinearMap.snd ℝ (Y × ℝ) ℝ).hasFDerivAt).sub hQ').prodMk
        (hP'.sub (ContinuousLinearMap.snd ℝ (Y × ℝ) ℝ).hasFDerivAt))
  let E := hF.toOpenPartialHomeomorph F hD (by decide)
  exact ⟨E,hF.mem_toOpenPartialHomeomorph_source hD (by decide),fun _ => rfl,hF.to_localInverse hD (by decide)⟩

end
end EMClassification
#print axioms EMClassification.original_corner_actual_two_gap_local_chart
