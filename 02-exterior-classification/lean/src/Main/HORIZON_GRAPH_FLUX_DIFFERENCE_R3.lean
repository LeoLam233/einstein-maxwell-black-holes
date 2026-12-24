import NULL_AREA_MOVING_PRIMITIVE_R3
import HORIZON_GRAPH_ELLIPTIC_SLOT

open Set Filter Function MeasureTheory
open scoped Topology ContDiff BigOperators
namespace EMClassification

/-- Exact difference flux in the original elliptic comparison:
the lower-order coefficient is not differentiated outside the
divergence and no sign assumption is imposed on its derivative. -/
theorem horizonGraph_flux_difference {ι : Type*} [Fintype ι]
    (A : ℝ → ι → ℝ) (C : ℝ → ℝ) (b w : ℝ) (db dw : ι → ℝ)
    (hA : ∀ j, ContDiff ℝ 1 (fun u => A u j)) (hC : ContDiff ℝ 1 C) :
    (∑ j, A w j * dw j) + C w - ((∑ j, A b j * db j) + C b) =
      (∑ j, A b j * (dw j-db j)) +
        (∫ θ in (0:ℝ)..1, (∑ j, deriv (fun u => A u j) (b+θ*(w-b)) * dw j) +
          deriv C (b+θ*(w-b))) * (w-b) := by
  let F : ℝ → ℝ := fun u => (∑ j, A u j * dw j) + C u
  let D : ℝ → ℝ := fun u => (∑ j, deriv (fun r => A r j) u * dw j) + deriv C u
  have hF (u : ℝ) : HasDerivAt F (D u) u := by
    exact (HasDerivAt.fun_sum (fun j _ =>
      ((hA j).differentiable (by decide) u).hasDerivAt.mul_const (dw j))).add
        ((hC.differentiable (by decide) u).hasDerivAt)
  have hDeriv (g : ℝ → ℝ) (hg : ContDiff ℝ 1 g) : Continuous (deriv g) := by
    have he (u : ℝ) : deriv g u = fderiv ℝ g u 1 :=
      ((hg.differentiable (by decide) u).hasFDerivAt.hasDerivAt).deriv
    have hc : Continuous (fderiv ℝ g) := continuous_iff_continuousAt.mpr (fun x =>
      (show ContDiffAt ℝ (0+1) g x from hg.contDiffAt).fderiv_right_succ.continuousAt)
    rw [show deriv g = (fun x => fderiv ℝ g x 1) from funext he]
    exact hc.clm_apply (continuous_const (y:=(1:ℝ)))
  have hDc : Continuous D := by
    have hA' (j : ι) : Continuous (deriv (fun u => A u j)) := hDeriv _ (hA j)
    have hC' : Continuous (deriv C) := hDeriv _ hC
    exact (continuous_finsetSum _ (fun j _ => (hA' j).mul continuous_const)).add hC'
  let V := w-b
  let r : ℝ → ℝ := fun θ => b+θ*V
  have hr (θ : ℝ) : HasDerivAt r V θ := by
    simpa only [one_mul] using (((hasDerivAt_id' θ).mul_const V).const_add b)
  have hComp (θ : ℝ) : HasDerivAt (F ∘ r) (D (r θ) * V) θ :=
    (hF (r θ)).comp θ (hr θ)
  have hCont : Continuous (fun θ => D (r θ) * V) :=
    (hDc.comp (continuous_const.add (continuous_id.mul continuous_const))).mul continuous_const
  have hI := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun θ _ => hComp θ) (hCont.intervalIntegrable 0 1)
  rw [intervalIntegral.integral_mul_const] at hI
  have h0 : r 0 = b := by simp [r]
  have h1 : r 1 = w := by dsimp only [r,V]; ring
  simp only [Function.comp_apply,h0,h1] at hI
  change _ = _ + (∫ θ in (0:ℝ)..1, D (r θ)) * V
  rw [hI]
  simp only [F,mul_sub,Finset.sum_sub_distrib]
  ring

end EMClassification
#print axioms EMClassification.horizonGraph_flux_difference
