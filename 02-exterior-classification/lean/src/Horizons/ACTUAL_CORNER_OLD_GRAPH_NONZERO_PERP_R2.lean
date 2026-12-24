import TOD6_HORIZON_ACTUAL_GRAPH_TANGENT_DEFINING_KERNEL
import TOD6_ACTUAL_HORIZON_BOTH_SMOOTH_PHYSICAL_RIGIDITY_FROM_ORIGINAL_INPUT

open Set Filter Function
open scoped Topology ContDiff Manifold
namespace EMClassification
noncomputable section

/-- Nonzero old written generator and all exact old graph tangent
pairings, for the same physical metric and normalized old chart. -/
theorem horizon_corner_old_graph_gradient_nonzero_perp
    (G : Cov2) (b : SpaceModel → ℝ) (y : SpaceModel) (hb : DifferentiableAt ℝ b y) :
    let X := fun x : SpaceModel => fluxBoxFrame 1 (by norm_num) (b x,x)
    let r := horizonActualGraphDefining b
    let z := X y
    let k := chartGradient G r z
    IsUnit (G z).det →
      k ≠ 0 ∧ ∀ u, chartB G z (fderiv ℝ X y u) k = 0 := by
  dsimp only
  let X := fun x : SpaceModel => fluxBoxFrame 1 (by norm_num) (b x,x)
  let r := horizonActualGraphDefining b
  let z := X y
  let k := chartGradient G r z
  intro hd
  have hD := (horizon_actual_graph_defining_fderiv b y hb).2.fderiv
  have hTime : fderiv ℝ r z (fluxBoxFrame 1 (by norm_num) (1,0)) = 1 := by
    change fderiv ℝ (horizonActualGraphDefining b) (X y) _ = 1
    rw [hD]
    obtain ⟨h₁,h₂⟩ := nullArea_fluxBoxFrame_one_coords 1 (0:SpaceModel)
    change (fluxBoxFrame 1 (by norm_num) (1,0)) 0 -
      fderiv ℝ b y (nullAreaGraphProjection (fluxBoxFrame 1 (by norm_num) (1,0))) = 1
    rw [h₁,h₂,map_zero,sub_zero]
  refine ⟨?_,?_⟩
  · intro h
    have hh := chartGradient_pair G r z (fluxBoxFrame 1 (by norm_num) (1,0)) hd
    change chartB G z _ k = _ at hh
    have hk : k = 0 := h
    rw [hk,map_zero,hTime] at hh
    exact zero_ne_one hh
  · intro u
    rw [chartGradient_pair G r z _ hd]
    exact (horizon_written_graph_tangent_iff_defining_kernel b hb _).mp ⟨u,rfl⟩

end
end EMClassification
#print axioms EMClassification.horizon_corner_old_graph_gradient_nonzero_perp
