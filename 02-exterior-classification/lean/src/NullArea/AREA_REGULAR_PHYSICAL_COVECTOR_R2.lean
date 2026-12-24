import NULL_AREA_PROJECTED_BEAM_DET_R3
import NULL_AREA_REGULAR_INVERSE_JET
import NULL_AREA_ACTUAL_BOX_METRIC

open Set Filter Function
open scoped Topology ContDiff
namespace EMClassification
noncomputable section

theorem nullAreaSpaceTime_vertical_base (v : SpaceTimeModel) :
    fluxBoxFrame 1 (by norm_num) (v 0,nullAreaGraphProjection v) = v := by
  ext i
  refine Fin.cases ?_ (fun j => ?_) i
  · change (1:ℝ)*v 0 = v 0
    rw [one_mul]
  · rfl

theorem nullAreaSpaceTime_vertical_one :
    fluxBoxFrame 1 (by norm_num) (1,0) = eAxis 0 := by
  rw [fluxBoxFrame_vertical]
  ext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [chronologyFixedTimeVector,eAxis]
  · simp [chronologyFixedTimeVector,eAxis,Fin.succ_ne_zero]

/-- On a regular inverse branch the signed flux covector reads
as the physical null contraction divided by the actual positive
vertical pairing. The tangent slots are precisely the affine-time
and initial two-sphere directions. -/
theorem nullArea_regularInverse_physical_covector (G : Cov2)
    {P : SpaceModel → SpaceTimeModel} {c : SpaceModel}
    {e : OpenPartialHomeomorph SpaceModel SpaceModel}
    (hP : ContDiffAt ℝ (1+1) P c)
    (he : (e : SpaceModel → SpaceModel) = nullAreaGraphProjection ∘ P)
    (hc : c ∈ e.source)
    (hr : (fderiv ℝ (nullAreaGraphProjection ∘ P) c).det ≠ 0)
    (K : SpaceTimeModel)
    (hOrth : ∀ i : Fin 3, chartB G (P c) K
      (fderiv ℝ P c ((EuclideanSpace.basisFun (Fin 3) ℝ) i)) = 0)
    (hVert : chartB G (P c) K (eAxis 0) ≠ 0)
    (v : ℝ × SpaceModel) :
    let q := fun x => P x 0
    chartB G (P c) K (fluxBoxFrame 1 (by norm_num) v) / chartB G (P c) K (eAxis 0) =
      v.1 - fderiv ℝ (q ∘ e.symm) (nullAreaGraphProjection (P c)) v.2 := by
  let F := nullAreaGraphProjection ∘ P
  let j := fluxBoxFrame 1 (by norm_num)
  let q := fun x => P x 0
  let D := fderiv ℝ P c
  let B := chartB G (P c)
  let pair : ℝ × SpaceModel →L[ℝ] ℝ := (B K).comp j.toContinuousLinearMap
  have hfd := nullAreaGraphProjection.contDiff.contDiffAt.comp c hP
  obtain ⟨J,hJ,hInv⟩ := nullArea_regular_inverse_jet hc he hfd hr
  have hq : HasFDerivAt q ((axisRead 0).comp D) c :=
    (axisRead 0).hasFDerivAt.comp c (hP.differentiableAt (by decide)).hasFDerivAt
  have hJ' : J.toContinuousLinearMap = nullAreaGraphProjection.comp D := by
    rw [hJ]
    exact (nullAreaGraphProjection.hasFDerivAt.comp c (hP.differentiableAt (by decide)).hasFDerivAt).fderiv
  have hD0 : ((B K).comp D).toLinearMap = 0 := by
    apply (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.ext
    intro i
    exact hOrth i
  have hSlot (w : SpaceModel) : pair (((axisRead 0).comp D) w,J w) = 0 := by
    rw [show J w = nullAreaGraphProjection (D w) from congrArg (fun L : SpaceModel →L[ℝ] SpaceModel => L w) hJ']
    change B K (fluxBoxFrame 1 (by norm_num) ((D w) 0,nullAreaGraphProjection (D w))) = 0
    rw [nullAreaSpaceTime_vertical_base]
    exact congrArg (fun L : SpaceModel →ₗ[ℝ] ℝ => L w) hD0
  have hx : e.symm (F c) = c := by
    rw [show F = (e : SpaceModel → SpaceModel) from he.symm]
    exact e.left_inv hc
  have hv : pair (1,0) = B K (eAxis 0) :=
    congrArg (B K) nullAreaSpaceTime_vertical_one
  have h := rayFlux_inverse_height_covector hq hx hInv pair hSlot
    (fun h => hVert (hv.symm.trans h)) v
  rw [hv] at h
  exact h

end
end EMClassification
#print axioms EMClassification.nullArea_regularInverse_physical_covector
