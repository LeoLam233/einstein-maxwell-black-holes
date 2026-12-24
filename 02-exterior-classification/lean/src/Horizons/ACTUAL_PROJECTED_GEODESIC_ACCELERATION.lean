import TOD6_HORIZON_ACTUAL_GRAPH_PROJECTED_CONNECTION

open Set Function
open scoped Topology ContDiff
namespace EMClassification
noncomputable section

/-- The lift of the intrinsic projected spray solves the same ambient
geodesic equation. The base point and both differential factors are from
the actual graph immersion; the equality is not an approximate ODE. -/
theorem horizon_actual_projected_geodesic_ambient_acceleration
    (G : Cov2) (b : SpaceModel → ℝ) (c v : ℝ → SpaceModel)
    (t : ℝ) (hb : ContDiffAt ℝ (1+1) b (c t))
    (hc : HasDerivAt c (v t) t) :
    let X := fun y : SpaceModel => fluxBoxFrame 1 (by norm_num) (b y,y)
    let W := immersionSecond G X (c t) (v t) (v t)
    let u := fun s => fderiv ℝ X (c s) (v s)
    fderiv ℝ (horizonActualGraphDefining b) (X (c t)) W = 0 →
    HasDerivAt v (-nullAreaGraphProjection W) t →
    HasDerivAt (X ∘ c) (u t) t ∧
    HasDerivAt u (-chartGamma G (X (c t)) (u t) (u t)) t := by
  dsimp only
  intro hw hv
  let X := fun y : SpaceModel => fluxBoxFrame 1 (by norm_num) (b y,y)
  let W := immersionSecond G X (c t) (v t) (v t)
  let u := fun s => fderiv ℝ X (c s) (v s)
  have hX : ContDiffAt ℝ (1+1) X (c t) :=
    (fluxBoxFrame 1 (by norm_num)).contDiff.contDiffAt.comp (c t) (hb.prodMk contDiffAt_id)
  have hDx : HasDerivAt (X ∘ c) (u t) t :=
    (hX.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t hc
  have hJ := ((hX.fderiv_right_succ.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t hc)
  have hU := hJ.clm_apply hv
  refine ⟨hDx,hU.congr_deriv ?_⟩
  change fderiv ℝ (fderiv ℝ X) (c t) (v t) (v t) +
    fderiv ℝ X (c t) (-nullAreaGraphProjection W) =
    -chartGamma G (X (c t)) (u t) (u t)
  rw [map_neg,horizon_actual_graph_projected_connection_exact G b hb (v t) (v t) hw]
  change _ - W = _
  rw [show W = (fderiv ℝ (fderiv ℝ X) (c t) (v t)) (v t) +
    chartGamma G (X (c t)) (u t) (u t) from immersionSecond_apply ..]
  abel

end
end EMClassification
#print axioms EMClassification.horizon_actual_projected_geodesic_ambient_acceleration