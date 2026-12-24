import TOD6_HORIZON_ACTUAL_CORNER_UNIFORM_OPENING_ENDPOINTS
import TOD6_HORIZON_ACTUAL_CORNER_CONNECTED_SIDE_LABEL_R3

open Set Filter Function Metric
open scoped Topology ContDiff
namespace EMClassification
noncomputable section

/-- The uniform cone reaches the particular original gradient label
on the whole aperture, not merely the union of the two positive-gap
components. The axis used for labels stays fixed as the endpoint moves. -/
theorem horizon_corner_uniform_cone_preserves_actual_axis_label
    (d : SpaceModel → ℝ) (hD : Continuous d) (d₀ : d 0 = 0)
    (x : ℕ → SpaceModel) (hx : Tendsto x atTop (𝓝 0)) (hPos : ∀ j, 0 < d (x j))
    (P : SpaceModel →L[ℝ] ℝ)
    (hP : Tendsto (fun j => fderiv ℝ d (x j)) atTop (𝓝 P))
    (axis : SpaceModel) (hAxis : 0 < P axis) (m : ℝ) (hm : 0 < m)
    (R C κ : ℝ) (hR : 0 < R) (hC : 0 ≤ C) (hκ : 0 < κ)
    (hSmooth : ∀ y ∈ ball (0:SpaceModel) R, 0 < d y → ContDiffAt ℝ (1+1) d y)
    (hH : ∀ y ∈ ball (0:SpaceModel) R, 0 < d y →
      ‖fderiv ℝ (fderiv ℝ d) y‖ ≤ C*(d y+‖fderiv ℝ d y‖))
    (hSigned : ∀ y ∈ ball (0:SpaceModel) R, 0 < d y →
      fderiv ℝ d y axis ≤ -κ ∨ κ ≤ fderiv ℝ d y axis) :
    ∃ δ > (0:ℝ), ∀ (e : SpaceModel), ‖e‖ = 1 → m ≤ P e →
      ∀ s ∈ Ioo 0 δ, 0 < d (s • e) ∧ κ ≤ fderiv ℝ d (s • e) axis := by
  obtain ⟨δ,hδ,hCone⟩ := horizon_actual_corner_all_uniform_opening_endpoints_positive_segments
    d hD d₀ x hx hPos P hP m hm R C hR hC hSmooth hH
  refine ⟨δ,hδ,?_⟩
  intro e he hMe s hs
  have hAxisLim : Tendsto (fun j => fderiv ℝ d (x j) axis) atTop (𝓝 (P axis)) :=
    (ContinuousLinearMap.apply ℝ ℝ axis).continuous.continuousAt.tendsto.comp hP
  have hBoth := (hCone e he hMe s hs).and (hAxisLim.eventually (Ioi_mem_nhds hAxis))
  obtain ⟨j,⟨w,l,hl,_,_,hEnd,hPath⟩,hJ⟩ := hBoth.exists
  let Y := fun r : ℝ => x j+r • w
  let A := fun r : ℝ => fderiv ℝ d (Y r) axis
  have hContY : Continuous Y := continuous_const.add (continuous_id.smul continuous_const)
  have hContA : ContinuousOn A (Icc 0 l) := by
    intro r hr
    have hHere := hPath r hr
    have hD₁ : ContinuousAt (fderiv ℝ d) (Y r) := (hSmooth _ hHere.1 hHere.2).fderiv_right_succ.continuousAt
    exact ((ContinuousLinearMap.apply ℝ ℝ axis).continuous.continuousAt.comp
      (hD₁.comp hContY.continuousAt)).continuousWithinAt
  have hA₀ : 0 < A 0 := by simpa only [A,Y,zero_smul,add_zero] using hJ
  have hLb := horizon_corner_true_connected_piece_keeps_derivative_label
    (Icc (0:ℝ) l) isPreconnected_Icc A hContA κ hκ
    (fun r hr => (hSigned (Y r) (hPath r hr).1 (hPath r hr).2).symm)
  have hGood : κ ≤ A l := by
    rcases hLb with hL|hBad
    · exact hL l ⟨hl.le,le_rfl⟩
    · exact ((not_le_of_gt ((neg_lt_zero.mpr hκ).trans hA₀)) (hBad 0 ⟨le_rfl,hl.le⟩)).elim
  change κ ≤ fderiv ℝ d (x j+l • w) axis at hGood
  have hDl := (hPath l ⟨hl.le,le_rfl⟩).2
  rw [hEnd] at hGood hDl
  exact ⟨hDl,hGood⟩

end
end EMClassification
#print axioms EMClassification.horizon_corner_uniform_cone_preserves_actual_axis_label
