import Mathlib.Analysis.Calculus.FDeriv.Congr
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

open Set Filter Function
open scoped Topology
namespace EMClassification

/-- A continuous local lift by an actual inverse chart inherits the
    authentic derivative of the written original path. Its forward
    differential sends this velocity back to the exact given velocity. -/
theorem horizon_actual_local_lift_written_velocity
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (e : OpenPartialHomeomorph E F) (Ψ : E → F) (ℓ : ℝ → E) (g : ℝ → F)
    (t : ℝ) (w : F)
    (hℓ : ContinuousAt ℓ t) (hSource : ℓ t ∈ e.source)
    (hSame : EqOn e Ψ e.source) (hEq : Ψ ∘ ℓ =ᶠ[𝓝 t] g)
    (hΨ : DifferentiableAt ℝ Ψ (ℓ t))
    (hInv : DifferentiableAt ℝ e.symm (g t))
    (hg : HasDerivAt g w t) :
    let v := fderiv ℝ e.symm (g t) w
    HasDerivAt ℓ v t ∧ fderiv ℝ Ψ (ℓ t) v = w := by
  have hDloc := hInv.hasFDerivAt.comp_hasDerivAt t hg
  have hEq' : ℓ =ᶠ[𝓝 t] e.symm ∘ g := by
    filter_upwards [hEq,hℓ.tendsto (e.open_source.mem_nhds hSource)] with z hz hzS
    exact (e.left_inv hzS).symm.trans (congrArg e.symm ((hSame hzS).trans hz))
  have hL := hDloc.congr_of_eventuallyEq hEq'
  refine ⟨hL,?_⟩
  have hD := hΨ.hasFDerivAt.comp_hasDerivAt t hL
  exact (hD.congr_of_eventuallyEq hEq.symm).unique hg

end EMClassification
#print axioms EMClassification.horizon_actual_local_lift_written_velocity