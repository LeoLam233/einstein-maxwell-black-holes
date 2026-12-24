import TOD2_NORM_GAUSS_PULL_R5
open Set Filter Function
open scoped Topology ContDiff
namespace EMClassification
noncomputable section
variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Exact Hessian of the original signed defining function pulled
through the original cut coordinate map: neither immersion Hessian
nor scalar Hessian is lost. -/
theorem other_end_actual_scalar_hessian_on_same_marked_immersion
    (j : E → X) (f : X → ℝ) (x w u : E)
    (hj : ContDiffAt ℝ (1+1) j x) (hf : ContDiffAt ℝ (1+1) f (j x)) :
    fderiv ℝ (fderiv ℝ (f ∘ j)) x w u =
      fderiv ℝ (fderiv ℝ f) (j x) (fderiv ℝ j x w) (fderiv ℝ j x u) +
      fderiv ℝ f (j x) (fderiv ℝ (fderiv ℝ j) x w u) := by
  let r := normCutLine x w
  have r0 : r 0 = x := by simp [r,normCutLine]
  have hZ : normCutLine x w 0 = x := r0
  have hj' := hj.differentiableAt (by decide)
  have hf' := hf.differentiableAt (by decide)
  have hj₂ := (hj.fderiv_right (m:=1) (by decide)).differentiableAt (by decide)
  have hf₂ := (hf.fderiv_right (m:=1) (by decide)).differentiableAt (by decide)
  have hJ := norm_cut_line_derivative j (x:=x) (A:=w) hj'
  have hA := hf₂.hasFDerivAt.comp_hasDerivAt_of_eq 0 hJ
    (show j x = (j ∘ r) 0 by simp [r0])
  have hB := (norm_cut_line_derivative (fderiv ℝ j) (x:=x) (A:=w) hj₂).clm_apply
    (hasDerivAt_const (0:ℝ) u)
  simp only [map_zero,add_zero] at hB
  have hP := hA.clm_apply hB
  have hNear : ∀ᶠ y in 𝓝 x, fderiv ℝ (f ∘ j) y u = fderiv ℝ f (j y) (fderiv ℝ j y u) := by
    have hJc := hj'.continuousAt
    filter_upwards [hj.eventually (by decide),
      hJc.tendsto.eventually (hf.eventually (by decide))] with y hy₁ hy₂
    have hyj := hy₁.differentiableAt (by decide)
    have hyf := hy₂.differentiableAt (by decide)
    rw [(hyf.hasFDerivAt.comp y hyj.hasFDerivAt).fderiv]
    rfl
  have hr := (normCutLine_jet x w).continuousAt.tendsto
  have hEq : (fun t => fderiv ℝ (f ∘ j) (r t) u) =ᶠ[𝓝 0]
      (fun t => (fderiv ℝ f ∘ (j ∘ r)) t ((fderiv ℝ j ∘ r) t u)) :=
    (show Tendsto r (𝓝 0) (𝓝 x) from by simpa only [hZ] using hr).eventually hNear
  have hL := ((hf.comp x hj).fderiv_right (m:=1) (by decide)).differentiableAt (by decide)
  have hL' := (norm_cut_line_derivative (fderiv ℝ (f ∘ j)) (x:=x) (A:=w) hL).clm_apply
    (hasDerivAt_const (0:ℝ) u)
  simp only [map_zero,add_zero] at hL'
  have he := hL'.unique (hP.congr_of_eventuallyEq hEq)
  simpa only [Function.comp_apply,r0,hZ,add_comm] using he

end
end EMClassification
#print axioms EMClassification.other_end_actual_scalar_hessian_on_same_marked_immersion