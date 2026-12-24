import TOD6_HORIZON_LOG_CHAIN_RULE_R4
import Mathlib.Analysis.Calculus.LocalExtr.Basic

open Set Filter Function
open scoped Topology
namespace EMClassification
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- At points used in the Moser weak test, the positive part
differential is the original logarithmic differential on {z>0}
and is zero on its complement (including the kink). -/
theorem horizon_moser_pospart_fderiv
    {z : E → ℝ} {x : E}
    (hz : ContinuousAt z x)
    (_hp : DifferentiableAt ℝ (fun y => max 0 (z y)) x) :
    fderiv ℝ (fun y => max 0 (z y)) x =
      if 0 < z x then fderiv ℝ z x else 0 := by
  by_cases h : 0 < z x
  · rw [ite_eq_left h]
    have hE : (fun y => max 0 (z y)) =ᶠ[𝓝 x] z := by
      filter_upwards [hz.tendsto.eventually (isOpen_Ioi.mem_nhds h)] with y hy
      exact max_eq_right (show 0 < z y from hy).le
    exact hE.fderiv_eq
  · rw [ite_eq_right h]
    have hl : IsLocalMin (fun y => max 0 (z y)) x :=
      Eventually.of_forall fun y => by
        change max 0 (z x) ≤ max 0 (z y)
        rw [max_eq_left (le_of_not_gt h)]
        exact le_max_left _ _
    exact hl.fderiv_eq_zero

end
end EMClassification
#print axioms EMClassification.horizon_moser_pospart_fderiv

