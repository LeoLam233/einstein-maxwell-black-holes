import TOD2_NORM_GAUSS_PULL_R5
open Set Filter Function
open scoped Topology ContDiff
namespace EMClassification
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- For the chosen smooth extension of the normalized normal, the
same conormal differentiates on an actual Cartesian direction with
all scale, metric and normal derivatives retained. -/
theorem other_end_actual_same_normalizing_factor_differentiates_conormal
    (f : E → ℝ) (h : E → E →L[ℝ] E →L[ℝ] ℝ)
    (s : E → ℝ) (v : E → E) (x w u : E)
    (hf : ContDiffAt ℝ (1+1) f x)
    (hh : DifferentiableAt ℝ h x) (hs : DifferentiableAt ℝ s x) (hv : DifferentiableAt ℝ v x)
    (hGerm : ∀ᶠ y in 𝓝 x, fderiv ℝ f y u = s y * h y (v y) u) :
    fderiv ℝ (fderiv ℝ f) x w u =
      fderiv ℝ s x w * h x (v x) u +
      s x * (fderiv ℝ h x w (v x) u + h x (fderiv ℝ v x w) u) := by
  let r := normCutLine x w
  have h0 : r 0 = x := by simp [r,normCutLine]
  have hZ : normCutLine x w 0 = x := h0
  have hd := norm_cut_line_derivative (fderiv ℝ f) (x:=x) (A:=w)
    ((hf.fderiv_right (m:=1) (by decide)).differentiableAt (by decide))
  have hL := hd.clm_apply (hasDerivAt_const (0:ℝ) u)
  simp only [map_zero,add_zero] at hL
  have hh' := norm_cut_line_derivative h (x:=x) (A:=w) hh
  have hv' := norm_cut_line_derivative v (x:=x) (A:=w) hv
  have hs' := norm_cut_line_derivative s (x:=x) (A:=w) hs
  have hR := (((hh'.clm_apply hv').clm_apply (hasDerivAt_const (0:ℝ) u)))
  simp only [map_zero,add_zero] at hR
  have hR' := hs'.mul hR
  have hr : Tendsto r (𝓝 0) (𝓝 x) := by
    have he := (normCutLine_jet x w).continuousAt.tendsto
    simpa only [hZ] using he
  have hEq : (fun t => fderiv ℝ f (r t) u) =ᶠ[𝓝 0]
      (fun t => s (r t) * h (r t) (v (r t)) u) := hr.eventually hGerm
  have he := hL.unique (hR'.congr_of_eventuallyEq hEq)
  simpa only [Function.comp_apply,h0,hZ,add_apply,add_comm] using he

end
end EMClassification
#print axioms EMClassification.other_end_actual_same_normalizing_factor_differentiates_conormal