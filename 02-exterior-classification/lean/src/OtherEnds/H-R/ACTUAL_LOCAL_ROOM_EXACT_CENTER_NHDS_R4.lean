import TOD6_OTHER_END_ACTUAL_STRAIGHT_HALF_ROOM_REFINEMENTS_R4
open Set Filter Metric
open scoped Topology
namespace EMClassification
noncomputable section

/-- The actual centered local inverse, with its old-open-side readback,
pays the exact map of neighborhood filters used by straightened rooms. -/
theorem other_end_actual_local_room_maps_center_nhds_exact
    {X M : Type*} [TopologicalSpace X] [TopologicalSpace M]
    (j : X → M) (k : M → X) (x : X) (p : M)
    (hJ : Tendsto j (𝓝 x) (𝓝 p)) (hK : Tendsto k (𝓝 p) (𝓝 x))
    (hKJ : ∀ᶠ y in 𝓝 p, j (k y) = y) : map j (𝓝 x) = 𝓝 p := by
  refine le_antisymm hJ (fun W hW => ?_)
  have hWp : j ⁻¹' W ∈ 𝓝 x := hW
  filter_upwards [hK.eventually hWp,hKJ] with y hy he
  change j (k y) ∈ W at hy
  rwa [he] at hy

end
end EMClassification
#print axioms EMClassification.other_end_actual_local_room_maps_center_nhds_exact
