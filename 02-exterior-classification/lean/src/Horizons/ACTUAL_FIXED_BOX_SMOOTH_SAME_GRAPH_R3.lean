import TOD2_WEDGE_ORIGINAL_ACTUAL_TWO_AXIS_GRAPHS_R2

open Set Filter Function
open scoped Topology ContDiff
namespace EMClassification
noncomputable section

/-- A change of physical timelike chart does not replace the old horizon
by a different graph. The unique zeros of its original defining germ
identify the implicit smooth root with the same specified height. -/
theorem horizon_fixed_box_same_graph_smooth_from_defining_germ
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (b : Y → ℝ) (f : Y × ℝ → ℝ) (x : Y)
    (h0 : f (x,b x) = 0)
    (hf : ContDiffAt ℝ ∞ f (x,b x))
    (hvert : fderiv ℝ f (x,b x) (0,1) ≠ 0)
    (hGraph : ∀ᶠ q in 𝓝 (x,b x), f q = 0 ↔ q.2 = b q.1) :
    ContDiffAt ℝ ∞ b x := by
  obtain ⟨a,hax,ha,hZero⟩ := WedgeEdge.original_axis_zero_is_produced_implicitly f x (b x) h0 hf hvert
  have hG : Tendsto (fun y => (y,a y)) (𝓝 x) (𝓝 (x,b x)) := by
    rw [← hax]
    exact tendsto_id.prodMk_nhds ha.continuousAt.tendsto
  have he : a =ᶠ[𝓝 x] b := by
    filter_upwards [hG.eventually hGraph,hZero] with y hy hz
    exact hy.mp hz
  exact ha.congr_of_eventuallyEq he.symm

end
end EMClassification
#print axioms EMClassification.horizon_fixed_box_same_graph_smooth_from_defining_germ
