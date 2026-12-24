import TOD6_OTHER_END_ACTUAL_TWO_HEIGHTS_MAX_LIPSCHITZ_R2
import Mathlib.Analysis.Calculus.MeanValue
open Set Filter Function Metric
open scoped Topology
namespace EMClassification
noncomputable section
variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Uniform center slope with slack gives a neighborhood on which
both actual root pieces, and therefore their maximum, have the same
Lipschitz constant. Only the size of the ball may depend on the point. -/
theorem other_end_actual_two_root_center_slopes_give_local_max_lipschitz
    (p : Y) (f g : Y → ℝ) (K : NNReal)
    (hDf : ∀ᶠ y in 𝓝 p, DifferentiableAt ℝ f y)
    (hDg : ∀ᶠ y in 𝓝 p, DifferentiableAt ℝ g y)
    (hCf : ContinuousAt (fun y => ‖fderiv ℝ f y‖) p)
    (hCg : ContinuousAt (fun y => ‖fderiv ℝ g y‖) p)
    (hf : ‖fderiv ℝ f p‖ < (K : ℝ))
    (hg : ‖fderiv ℝ g p‖ < (K : ℝ)) :
    ∃ r > 0, LipschitzOnWith K f (ball p r) ∧ LipschitzOnWith K g (ball p r) ∧
      LipschitzOnWith K (fun y => max (f y) (g y)) (ball p r) := by
  have hF : ∀ᶠ y in 𝓝 p, ‖fderiv ℝ f y‖ < (K : ℝ) :=
    hCf (Iio_mem_nhds hf)
  have hG : ∀ᶠ y in 𝓝 p, ‖fderiv ℝ g y‖ < (K : ℝ) :=
    hCg (Iio_mem_nhds hg)
  have h : ∀ᶠ y in 𝓝 p, (DifferentiableAt ℝ f y ∧ ‖fderiv ℝ f y‖ < (K : ℝ)) ∧
      (DifferentiableAt ℝ g y ∧ ‖fderiv ℝ g y‖ < (K : ℝ)) :=
    (hDf.and hF).and (hDg.and hG)
  obtain ⟨r,hr,hB⟩ := Metric.mem_nhds_iff.mp h
  have hLip (u : Y → ℝ)
      (hU : ∀ y ∈ ball p r, DifferentiableAt ℝ u y ∧ ‖fderiv ℝ u y‖ ≤ (K : ℝ)) :
      LipschitzOnWith K u (ball p r) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro y hy z hz
    simp only [dist_eq_norm]
    exact Convex.norm_image_sub_le_of_norm_fderiv_le
      (fun v hv => (hU v hv).1) (fun v hv => (hU v hv).2)
      (convex_ball p r) hz hy
  have hLf := hLip f (fun y hy => ⟨(hB hy).1.1,(hB hy).1.2.le⟩)
  have hLg := hLip g (fun y hy => ⟨(hB hy).2.1,(hB hy).2.2.le⟩)
  exact ⟨r,hr,hLf,hLg,other_end_two_actual_constraint_heights_max_lipschitz _ f g K hLf hLg⟩

end
end EMClassification
#print axioms EMClassification.other_end_actual_two_root_center_slopes_give_local_max_lipschitz