import NULL_AREA_PROJECTED_DET_REGULARITY
import NULL_AREA_AFFINE_ABS_REGULARITY_R2
import NULL_AREA_ACTUAL_WEIGHTED_DIVERGENCE_R3

open Set Filter Function
open scoped Topology ContDiff BigOperators
namespace EMClassification
noncomputable section

/-- The genuine volume factor remains C¹ even when the projected
beam determinant vanishes, since the spacetime metric is Lorentzian. -/
theorem nullArea_volumeFactor_contDiffAt
    (G : Cov2) {z : SpaceTimeModel} (hdet : (G z).det < 0)
    (hG : ∀ i j, ContDiffAt ℝ 1 (fun x => G x i j) z) :
    ContDiffAt ℝ 1 (chartVolumeDensity G) z := by
  have hD := nullArea_matrix_det_contDiffAt G hG
  have h := hD.neg.sqrt (neg_ne_zero.mpr hdet.ne)
  apply h.congr_of_eventuallyEq
  filter_upwards [hD.continuousAt.eventually (Iio_mem_nhds hdet)] with x hx
  exact congrArg Real.sqrt (abs_of_neg hx)

/-- Positivity of the vertical/transmitted pairing separates the
area from the possibly vanishing projected determinant. Its
coordinate coefficient is C¹ along and transverse to the ray. -/
theorem nullArea_verticalPair_contDiffAt
    (G : Cov2) {P : SpaceModel → SpaceTimeModel} {x : SpaceModel}
    (hG : ∀ i j, ContDiffAt ℝ 1 (fun y => G y i j) (P x))
    (hP : ContDiffAt ℝ (1+1) P x) (u : SpaceModel) :
    ContDiffAt ℝ 1 (fun y => chartB G (P y) (eAxis 0) (fderiv ℝ P y u)) x := by
  let V : SpaceModel → SpaceTimeModel := fun y => fderiv ℝ P y u
  have hv : ContDiffAt ℝ 1 V x := hP.fderiv_right_succ.clm_apply contDiffAt_const
  have hPs : ContDiffAt ℝ 1 P x := hP.of_le (by decide)
  have he : (fun y => chartB G (P y) (eAxis 0) (fderiv ℝ P y u)) =
     (fun y => ∑ i : Ix4, ∑ j : Ix4, G (P y) i j * (eAxis 0 i * V y j)) :=
    funext fun y => chartB_eval G (P y) (eAxis 0) (V y)
  rw [he]
  apply ContDiffAt.sum
  intro i _
  apply ContDiffAt.sum
  intro j _
  exact ((hG i j).comp x hPs).mul (contDiffAt_const.mul ((axisRead j).contDiff.contDiffAt.comp x hv))

end
end EMClassification
#print axioms EMClassification.nullArea_volumeFactor_contDiffAt
#print axioms EMClassification.nullArea_verticalPair_contDiffAt
