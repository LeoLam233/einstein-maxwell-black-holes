import NULL_AREA_PROJECTED_BEAM_EUCLID_WEIGHT_R3
import NULL_AREA_REGULAR_PHYSICAL_COVECTOR_R2

open Set Filter Function
open scoped Topology ContDiff
namespace EMClassification
noncomputable section

/-- Pointwise signed branch integrand, directly in the single
Euclidean beam used by the area formula. The normalized ray area is
multiplied by its genuine initial sphere density, while the graph
covector is evaluated on the actual vector field at the image. -/
theorem nullArea_regular_affine_branch_flux (G : Cov2)
    {P : SpaceModel → SpaceTimeModel} {c : SpaceModel}
    {e : OpenPartialHomeomorph SpaceModel SpaceModel}
    (hP : ContDiffAt ℝ (1+1) P c)
    (he : (e : SpaceModel → SpaceModel) = nullAreaGraphProjection ∘ P)
    (hc : c ∈ e.source) (hr : (fderiv ℝ (nullAreaGraphProjection ∘ P) c).det ≠ 0)
    (hs : ∀ u v, chartB G (P c) u v = chartB G (P c) v u)
    (hd : (G (P c)).det < 0) (D : ℝ → ℝ) (s : ℝ)
    (h₀ : 0 < D 0) (v : ℝ × SpaceModel) :
    let Q := EuclideanSpace.basisFun (Fin 3) ℝ
    let U := fun i => fderiv ℝ P c (Q i)
    let B := chartB G (P c)
    let κ := B (eAxis 0) (U 0)
    let Δ := rayGramDet (B (U 1) (U 1)) (B (U 1) (U 2)) (B (U 2) (U 2))
    let F := nullAreaGraphProjection ∘ P
    let q := fun x => P x 0
    (∀ i, B (U 0) (U i) = 0) → 0 < κ → 0 ≤ Δ → D s = Δ →
    |(fderiv ℝ F c).det| *
      (chartVolumeDensity G (P c) * (v.1 - fderiv ℝ (q ∘ e.symm) (F c) v.2)) =
    normalizedRayArea D s * Real.sqrt (D 0) * B (U 0) (fluxBoxFrame 1 (by norm_num) v) := by
  dsimp only
  intro hOrth hκ hΔ hD
  let U := fun i => fderiv ℝ P c ((EuclideanSpace.basisFun (Fin 3) ℝ) i)
  let B := chartB G (P c)
  have hκ' : B (U 0) (eAxis 0) = B (eAxis 0) (U 0) := hs _ _
  have hq := nullArea_regularInverse_physical_covector G hP he hc hr
    (U 0) hOrth (fun h => hκ.ne' (hκ'.symm.trans h)) v
  change B (U 0) (fluxBoxFrame 1 (by norm_num) v) / B (U 0) (eAxis 0) = _ at hq
  rw [hκ'] at hq
  have hW := (nullArea_projectedBeam_euclid_weight G P
    (hP.differentiableAt (by decide)) hs hd (hOrth 0) (hOrth 1) (hOrth 2) hκ hΔ).1
  change |(fderiv ℝ (nullAreaGraphProjection ∘ P) c).det| *
    (chartVolumeDensity G (P c) *
      (v.1-fderiv ℝ ((fun x => P x 0) ∘ e.symm) (nullAreaGraphProjection (P c)) v.2)) =
    normalizedRayArea D s * Real.sqrt (D 0) * B (U 0) (fluxBoxFrame 1 (by norm_num) v)
  rw [← hq,normalizedRayArea_mul_start h₀,chartVolumeDensity]
  rw [← mul_assoc,mul_comm |(fderiv ℝ (nullAreaGraphProjection ∘ P) c).det|,hW,← hD]
  let k := B (eAxis 0) (U 0)
  let w := B (U 0) (fluxBoxFrame 1 (by norm_num) v)
  have hk : k ≠ 0 := hκ.ne'
  change k * Real.sqrt (D s) * (w/k) = Real.sqrt (D s) * w
  calc
    _ = (k/k) * (Real.sqrt (D s)*w) := by ring
    _ = _ := by rw [div_self hk,one_mul]

end
end EMClassification
#print axioms EMClassification.nullArea_regular_affine_branch_flux
