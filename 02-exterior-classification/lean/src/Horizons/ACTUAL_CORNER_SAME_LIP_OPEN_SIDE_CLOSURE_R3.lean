import TOD6_HORIZON_ACTUAL_CORNER_ACTUAL_EPIGRAPH_LIP_SMOOTH_JET_R4

open Set Filter Function Metric
open scoped Topology
namespace EMClassification
noncomputable section

/-- Each point of the same Lipschitz lip is in the closure of the
same open positive side, even after the common smooth-extension
window is intersected. The approximants move only up the true axis. -/
theorem horizon_corner_same_lip_in_closure_written_open_side
    (a : SpaceModel → ℝ) (O : Set SpaceModel) (T : Set (SpaceModel × ℝ))
    (hT : IsOpen T) (y : SpaceModel) (hy : y ∈ O)
    (hyT : (y,a y) ∈ T) (top : ℝ) (hTop : a y < top) :
    (y,a y) ∈ closure (T ∩ originalWedgeEpigraph a O top) := by
  have hA : Tendsto (fun eps : ℝ => (y,a y+eps)) (𝓝[>] (0:ℝ)) (𝓝 (y,a y)) := by
    have hc : ContinuousAt (fun eps : ℝ => (y,a y+eps)) 0 :=
      continuousAt_const.prodMk (continuousAt_const.add continuousAt_id)
    have h : Tendsto (fun eps : ℝ => (y,a y+eps)) (𝓝[>] (0:ℝ)) (𝓝 (y,a y+0)) :=
      hc.tendsto.mono_left nhdsWithin_le_nhds
    simpa only [add_zero] using h
  have hB : ∀ᶠ eps : ℝ in 𝓝[>] (0:ℝ), (y,a y+eps) ∈ T :=
    hA.eventually (hT.mem_nhds hyT)
  have hUB : ∀ᶠ eps : ℝ in 𝓝[>] (0:ℝ), a y+eps < top := by
    have h := hA.eventually ((isOpen_lt continuous_snd continuous_const).mem_nhds hTop)
    exact h
  have hC : ∀ᶠ eps : ℝ in 𝓝[>] (0:ℝ),
      (y,a y+eps) ∈ T ∩ originalWedgeEpigraph a O top := by
    filter_upwards [hB,hUB,self_mem_nhdsWithin] with eps he hupper hp
    exact ⟨he,hy,lt_add_of_pos_right _ hp,hupper⟩
  exact mem_closure_of_tendsto hA hC

end
end EMClassification
#print axioms EMClassification.horizon_corner_same_lip_in_closure_written_open_side
