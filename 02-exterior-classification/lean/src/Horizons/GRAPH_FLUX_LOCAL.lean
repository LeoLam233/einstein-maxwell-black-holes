import NULL_AREA_MOVING_PRIMITIVE_R3
import HORIZON_GRAPH_ELLIPTIC_SLOT

open Set Filter Function MeasureTheory
open scoped Topology ContDiff BigOperators
namespace EMClassification

/-- Exact difference flux in the original elliptic comparison:
the lower-order coefficient is not differentiated outside the
divergence and no sign assumption is imposed on its derivative. -/
theorem horizonGraph_flux_difference_local {ι : Type*} [Fintype ι]
    (A : ℝ → ι → ℝ) (C : ℝ → ℝ) (b w : ℝ) (db dw : ι → ℝ)
    (O : Set ℝ) (hSeg : ∀ θ ∈ uIcc (0:ℝ) 1, b+θ*(w-b) ∈ O)
    (hA : ∀ j u, u ∈ O → ContDiffAt ℝ 1 (fun v => A v j) u)
    (hC : ∀ u, u ∈ O → ContDiffAt ℝ 1 C u) :
    (∑ j, A w j * dw j) + C w - ((∑ j, A b j * db j) + C b) =
      (∑ j, A b j * (dw j-db j)) +
        (∫ θ in (0:ℝ)..1, (∑ j, deriv (fun u => A u j) (b+θ*(w-b)) * dw j) +
          deriv C (b+θ*(w-b))) * (w-b) := by
  let F : ℝ → ℝ := fun u => (∑ j, A u j * dw j) + C u
  let D : ℝ → ℝ := fun u => (∑ j, deriv (fun r => A r j) u * dw j) + deriv C u
  have hF (u : ℝ) (hu : u ∈ O) : HasDerivAt F (D u) u := by
    exact (HasDerivAt.fun_sum (fun j _ =>
      ((hA j u hu).differentiableAt (by decide)).hasDerivAt.mul_const (dw j))).add
        (((hC u hu).differentiableAt (by decide)).hasDerivAt)
  have hDeriv (g : ℝ → ℝ) (hg : ∀ u, u ∈ O → ContDiffAt ℝ 1 g u) :
      ContinuousOn (deriv g) O := by
    intro u hu
    have hr : ContinuousAt (fun x => fderiv ℝ g x 1) u :=
      (show ContDiffAt ℝ (0+1) g u from hg u hu).fderiv_right_succ.continuousAt.clm_apply continuousAt_const
    apply hr.continuousWithinAt.congr _ _
    · intro v hv
      exact (((hg v hv).differentiableAt (by decide)).hasFDerivAt.hasDerivAt).deriv
    · exact (((hg u hu).differentiableAt (by decide)).hasFDerivAt.hasDerivAt).deriv
  have hDc : ContinuousOn D O := by
    have hA' (j : ι) : ContinuousOn (deriv (fun u => A u j)) O := hDeriv _ (hA j)
    have hC' : ContinuousOn (deriv C) O := hDeriv _ hC
    exact (continuousOn_finsetSum _ (fun j _ => (hA' j).mul continuousOn_const)).add hC'
  let V := w-b
  let r : ℝ → ℝ := fun θ => b+θ*V
  have hr (θ : ℝ) : HasDerivAt r V θ := by
    simpa only [one_mul] using (((hasDerivAt_id' θ).mul_const V).const_add b)
  have hComp (θ : ℝ) (hθ : θ ∈ uIcc (0:ℝ) 1) :
      HasDerivAt (F ∘ r) (D (r θ) * V) θ := (hF (r θ) (hSeg θ hθ)).comp θ (hr θ)
  have hCont : ContinuousOn (fun θ => D (r θ) * V) (uIcc (0:ℝ) 1) :=
    (hDc.comp (continuous_const.add (continuous_id.mul continuous_const)).continuousOn hSeg).mul continuousOn_const
  have hI := intervalIntegral.integral_eq_sub_of_hasDerivAt hComp hCont.intervalIntegrable
  rw [intervalIntegral.integral_mul_const] at hI
  have h0 : r 0 = b := by simp [r]
  have h1 : r 1 = w := by dsimp only [r,V]; ring
  simp only [Function.comp_apply,h0,h1] at hI
  change _ = _ + (∫ θ in (0:ℝ)..1, D (r θ)) * V
  rw [hI]
  simp only [F,mul_sub,Finset.sum_sub_distrib]
  ring

end EMClassification
#print axioms EMClassification.horizonGraph_flux_difference_local
