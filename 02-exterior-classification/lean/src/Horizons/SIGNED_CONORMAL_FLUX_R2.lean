import TOD6_AFFINE_GRAPH_POINT_FLUX
import TOD6_HORIZON_SIGNED_PROJECTED_GRAM_R2

open Set Filter Function
open scoped Topology ContDiff
namespace EMClassification
noncomputable section

/-- The actual graph-conormal density on a null support reads its
true screen area times the null-generator derivative. The original
branch determinant proof is reused without imposing the ray ODE
or a separate auxiliary area variable. -/
theorem horizon_upper_support_conormal_screen_flux_signed
    (G : Cov2) (P : SpaceModel → SpaceTimeModel) {c : SpaceModel}
    (e : OpenPartialHomeomorph SpaceModel SpaceModel)
    (hP : ContDiffAt ℝ (1+1) P c)
    (he : (e : SpaceModel → SpaceModel) = nullAreaGraphProjection ∘ P)
    (hc : c ∈ e.source)
    (hr : (fderiv ℝ (nullAreaGraphProjection ∘ P) c).det ≠ 0)
    (hs : ∀ u v, chartB G (P c) u v = chartB G (P c) v u)
    (hd : (G (P c)).det < 0)
    (X : SpaceTimeModel → SpaceTimeModel)
    (b : SpaceModel → ℝ) (hb : b (nullAreaGraphProjection (P c)) = P c 0) :
    let Q := EuclideanSpace.basisFun (Fin 3) ℝ
    let U := fun i => fderiv ℝ P c (Q i)
    let B := chartB G (P c)
    let κ := B (eAxis 0) (U 0)
    let Δ := rayGramDet (B (U 1) (U 1)) (B (U 1) (U 2)) (B (U 2) (U 2))
    let F := nullAreaGraphProjection ∘ P
    let J := fluxBoxFrame 1 (by norm_num)
    let ρ := fun x => chartVolumeDensity G (J (b x,x))
    let V := fun x => J.symm (X (J (b x,x)))
    let q := fun x => P x 0
    (∀ i, B (U 0) (U i) = 0) → κ ≠ 0 → 0 ≤ Δ →
    |(fderiv ℝ F c).det| * nullAreaGraphFluxDensity (q ∘ e.symm) ρ V (F c) =
      (|κ| / κ) * Real.sqrt Δ * B (U 0) (X (P c)) := by
  dsimp only
  intro hOrth hκ hΔ
  let J := fluxBoxFrame 1 (by norm_num)
  let U := fun i => fderiv ℝ P c ((EuclideanSpace.basisFun (Fin 3) ℝ) i)
  let B := chartB G (P c)
  let Δ := rayGramDet (B (U 1) (U 1)) (B (U 1) (U 2)) (B (U 2) (U 2))
  let κ := B (eAxis 0) (U 0)
  let y := nullAreaGraphProjection (P c)
  let F := nullAreaGraphProjection ∘ P
  let v := J.symm (X (P c))
  have hRead : J (b y,y) = P c := by
    rw [hb]
    exact nullAreaSpaceTime_vertical_base (P c)
  have hκ' : B (U 0) (eAxis 0) = κ := hs _ _
  have hq := nullArea_regularInverse_physical_covector G hP he hc hr
    (U 0) hOrth (fun h => hκ (hκ'.symm.trans h)) v
  change B (U 0) (J v) / B (U 0) (eAxis 0) = _ at hq
  rw [hκ',show J v = X (P c) from J.apply_symm_apply _] at hq
  have hW := nullArea_projectedBeam_euclid_weight_abs G P
    (hP.differentiableAt (by decide)) hs hd (hOrth 0) (hOrth 1) (hOrth 2) hΔ
  rw [nullArea_graphFluxDensity_linear_read]
  change |(fderiv ℝ F c).det| *
    (chartVolumeDensity G (J (b y,y)) *
      ((J.symm (X (J (b y,y)))).1 -
        fderiv ℝ ((fun a => P a 0) ∘ e.symm) y (J.symm (X (J (b y,y)))).2)) =
    (|κ| / κ) * Real.sqrt Δ * B (U 0) (X (P c))
  rw [hRead,← hq,chartVolumeDensity,← mul_assoc,
    mul_comm |(fderiv ℝ F c).det|,hW]
  ring

end
end EMClassification
#print axioms EMClassification.horizon_upper_support_conormal_screen_flux_signed
