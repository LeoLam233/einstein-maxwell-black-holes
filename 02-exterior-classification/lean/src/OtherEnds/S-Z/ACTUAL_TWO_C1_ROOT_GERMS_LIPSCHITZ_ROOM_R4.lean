import TOD6_ACTUAL_HORIZON_EXP_SLOT_LIMIT
import TOD6_OTHER_END_ACTUAL_TWO_ROOT_CENTER_SLOPE_LOCAL_MAX_LIPSCHITZ
import Mathlib.Analysis.Calculus.ContDiff.RCLike
open Set Filter Function Metric
open scoped Topology ContDiff
namespace EMClassification
noncomputable section
variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Center C¹ information, with one slope margin, suffices for a common
Lipschitz room. Smoothness of inactive continued roots is used only
locally and can be reduced to finite order. -/
theorem other_end_actual_two_C1_root_germs_give_common_lipschitz_max_room
    (p : Y) (f g : Y → ℝ) (C : NNReal)
    (hF : ContDiffAt ℝ 1 f p) (hG : ContDiffAt ℝ 1 g p)
    (hf : ‖fderiv ℝ f p‖ < (C : ℝ)) (hg : ‖fderiv ℝ g p‖ < (C : ℝ)) :
    ∃ r > 0, LipschitzOnWith C f (ball p r) ∧ LipschitzOnWith C g (ball p r) ∧
      LipschitzOnWith C (fun y => max (f y) (g y)) (ball p r) := by
  have hDf : ∀ᶠ y in 𝓝 p, DifferentiableAt ℝ f y :=
    (hF.eventually (by simp)).mono (fun _ h => h.differentiableAt (by simp))
  have hDg : ∀ᶠ y in 𝓝 p, DifferentiableAt ℝ g y :=
    (hG.eventually (by simp)).mono (fun _ h => h.differentiableAt (by simp))
  have hcf : ContDiffAt ℝ ((0 : WithTop ENat) + 1) f p := hF
  have hCf : ContinuousAt (fun y => ‖fderiv ℝ f y‖) p := hcf.fderiv_right_succ.continuousAt.norm
  have hcg : ContDiffAt ℝ ((0 : WithTop ENat) + 1) g p := hG
  have hCg : ContinuousAt (fun y => ‖fderiv ℝ g y‖) p := hcg.fderiv_right_succ.continuousAt.norm
  exact other_end_actual_two_root_center_slopes_give_local_max_lipschitz p f g C hDf hDg hCf hCg hf hg

end
end EMClassification
#print axioms EMClassification.other_end_actual_two_C1_root_germs_give_common_lipschitz_max_room
