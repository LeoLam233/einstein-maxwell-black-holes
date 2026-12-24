import NULL_AREA_GRAPH_FLUX_LINEAR_READ_R2
import NULL_AREA_REGULAR_AFFINE_BRANCH_FLUX_R4

open Set Filter Function
open scoped Topology ContDiff
namespace EMClassification
noncomputable section

/-- Insert the tested four-vector into exactly the same Euclidean
affine graph chart used for the change of variables, with no
independent proxy flux. -/
theorem nullArea_affine_graph_point_flux (G : Cov2)
    (P : SpaceModel → SpaceTimeModel) {c : SpaceModel}
    (e : OpenPartialHomeomorph SpaceModel SpaceModel)
    (hP : ContDiffAt ℝ (1+1) P c)
    (he : (e : SpaceModel → SpaceModel) = nullAreaGraphProjection ∘ P)
    (hc : c ∈ e.source)
    (hr : (fderiv ℝ (nullAreaGraphProjection ∘ P) c).det ≠ 0)
    (hs : ∀ u v, chartB G (P c) u v = chartB G (P c) v u)
    (hd : (G (P c)).det < 0)
    (D : ℝ → ℝ) (s : ℝ) (h₀ : 0 < D 0)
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
    (∀ i, B (U 0) (U i) = 0) → 0 < κ → 0 ≤ Δ → D s = Δ →
    |(fderiv ℝ F c).det| * nullAreaGraphFluxDensity (q ∘ e.symm) ρ V (F c) =
      normalizedRayArea D s * Real.sqrt (D 0) * B (U 0) (X (P c)) := by
  dsimp only
  intro hOrth hκ hΔ hD
  let J := fluxBoxFrame 1 (by norm_num)
  have hRead : J (b (nullAreaGraphProjection (P c)),nullAreaGraphProjection (P c)) = P c := by
    rw [hb]
    ext i
    refine Fin.cases ?_ (fun j => ?_) i
    · change 1 * P c 0 = P c 0
      exact one_mul _
    · rfl
  have h := nullArea_regular_affine_branch_flux G (P:=P) (c:=c) (e:=e) hP he hc hr hs hd D s h₀
    (J.symm (X (P c))) hOrth hκ hΔ hD
  rw [J.apply_symm_apply] at h
  rw [nullArea_graphFluxDensity_linear_read]
  let y := nullAreaGraphProjection (P c)
  let x := J (b y,y)
  have hx : x = P c := hRead
  change |(fderiv ℝ (nullAreaGraphProjection ∘ P) c).det| *
    (chartVolumeDensity G x * ((J.symm (X x)).1 -
      fderiv ℝ ((fun v => P v 0) ∘ e.symm) y (J.symm (X x)).2)) = _
  rw [hx]
  exact h

end
end EMClassification
#print axioms EMClassification.nullArea_affine_graph_point_flux
