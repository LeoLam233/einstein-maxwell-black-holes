import TOD6_OTHER_END_ACTUAL_SMOOTH_SIGNED_ROOT_ROOM_R2
open Set Filter Function Metric
open scoped Topology
namespace EMClassification
noncomputable section

/-- A positive genuine one-dimensional clock gives the other side of
the inverse too. This is local; the curve's chart need not be globally
single-valued on an entire source interval. -/
theorem other_end_actual_positive_clock_and_right_inverse_give_bilateral_local_readback
    (F b : ℝ → ℝ) (t : ℝ) (hF0 : F t=0) (hb0 : b 0=t)
    (hb : ContinuousAt b 0)
    (hD : ∀ᶠ u in 𝓝 t, ∃ d > 0, HasDerivAt F d u)
    (hRight : ∀ᶠ z in 𝓝 (0:ℝ), F (b z)=z) :
    ∀ᶠ u in 𝓝 t, b (F u)=u := by
  obtain ⟨d,_,hd⟩ := hD.self_of_nhds
  have hFt : Tendsto F (𝓝 t) (𝓝 0) := by
    have h := hd.continuousAt.tendsto
    rw [hF0] at h; exact h
  have hbt : Tendsto b (𝓝 0) (𝓝 t) := by
    have h := hb.tendsto
    rw [hb0] at h; exact h
  obtain ⟨δ,hδ,hAll⟩ := Metric.mem_nhds_iff.mp hD
  have hMono : StrictMonoOn F (ball t δ) := by
    apply strictMonoOn_of_deriv_pos (convex_ball _ _)
    · intro u hu; obtain ⟨_,_,h⟩ := hAll hu; exact h.continuousAt.continuousWithinAt
    · intro u hu; rw [isOpen_ball.interior_eq] at hu
      obtain ⟨e,he,h⟩ := hAll hu
      rwa [h.deriv]
  filter_upwards [ball_mem_nhds t hδ,(hbt.comp hFt).eventually (ball_mem_nhds t hδ),
    hFt.eventually hRight] with u hu hv hEq
  exact hMono.injOn hv hu hEq

end
end EMClassification
#print axioms EMClassification.other_end_actual_positive_clock_and_right_inverse_give_bilateral_local_readback
