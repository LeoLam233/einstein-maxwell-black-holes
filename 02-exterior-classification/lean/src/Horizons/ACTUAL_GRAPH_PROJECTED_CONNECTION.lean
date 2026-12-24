import TOD6_HORIZON_ACTUAL_GRAPH_TANGENT_DEFINING_KERNEL
import TOD6_HORIZON_NULL_SHAPE_ACTUAL_IMMERSION_TANGENT

open Set Function
open scoped Topology ContDiff
namespace EMClassification
noncomputable section

/-- The degenerate induced metric is not inverted. Use the original graph's
spatial projection, which is a genuine left inverse on the same tangent
space, to pull the ambient connection back to the sheet. -/
theorem horizon_actual_graph_projected_connection_exact
    (G : Cov2) (b : SpaceModel → ℝ) {x : SpaceModel}
    (hb : ContDiffAt ℝ (1+1) b x) (a d : SpaceModel) :
    let X := fun y : SpaceModel => fluxBoxFrame 1 (by norm_num) (b y,y)
    let W := immersionSecond G X x a d
    fderiv ℝ (horizonActualGraphDefining b) (X x) W = 0 →
      fderiv ℝ X x (nullAreaGraphProjection W) = W := by
  dsimp only
  intro hW
  let X := fun y : SpaceModel => fluxBoxFrame 1 (by norm_num) (b y,y)
  have hb' := hb.differentiableAt (by norm_num)
  let W := immersionSecond G X x a d
  obtain ⟨v,hv⟩ := (horizon_written_graph_tangent_iff_defining_kernel b hb' W).mpr hW
  have hX : DifferentiableAt ℝ X x :=
    (fluxBoxFrame 1 (by norm_num)).differentiableAt.comp x (hb'.prodMk differentiableAt_id)
  have hπ : nullAreaGraphProjection ∘ X = id := by
    funext y
    exact (nullArea_fluxBoxFrame_one_coords (b y) y).2
  have hComp := nullAreaGraphProjection.hasFDerivAt.comp x hX.hasFDerivAt
  rw [hπ] at hComp
  have hD := hComp.fderiv
  have hL (u : SpaceModel) : nullAreaGraphProjection (fderiv ℝ X x u) = u := by
    have hEq := congrArg (fun L : SpaceModel →L[ℝ] SpaceModel => L u) hD.symm
    simpa only [fderiv_id,ContinuousLinearMap.id_apply,ContinuousLinearMap.comp_apply] using hEq
  have hproj : nullAreaGraphProjection W = v := by rw [← hv,hL]
  rw [hproj]
  exact hv

end
end EMClassification
#print axioms EMClassification.horizon_actual_graph_projected_connection_exact