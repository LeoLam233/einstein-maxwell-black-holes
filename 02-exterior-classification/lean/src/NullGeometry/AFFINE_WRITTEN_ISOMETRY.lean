import NULL_AREA_ACTUAL_BOX_PAIR_R2
import GEODESIC_ACTUAL_WRITTEN_ISOMETRY
import NULL_AREA_ACTUAL_VOLUME_NEGATIVE_R3

open Set Filter Function
open scoped Topology ContDiff Manifold
namespace EMClassification
noncomputable section

/-- An affine graph chart is a genuine written isometry, since its
metric is the pullback of the original physical chart matrix. -/
theorem nullArea_affine_writtenIsometry (G : Cov2) (z₀ x : SpaceTimeModel)
    (L : SpaceTimeModel ≃L[ℝ] SpaceTimeModel) :
    WrittenIsometryAt (nullFluxBoxMetric G z₀ L) G (fun y => z₀+L y) x := by
  refine ⟨contDiffAt_const.add L.contDiff.contDiffAt,Filter.Eventually.of_forall ?_⟩
  intro y u v
  have hd : fderiv ℝ (fun z : SpaceTimeModel => z₀+L z) y = L.toContinuousLinearMap :=
    (L.toContinuousLinearMap.hasFDerivAt.const_add z₀).fderiv
  change chartB G (z₀+L y) (fderiv ℝ (fun z => z₀+L z) y u)
      (fderiv ℝ (fun z => z₀+L z) y v) = chartB (nullFluxBoxMetric G z₀ L) y u v
  rw [hd]
  exact (nullFluxBoxMetric_bilinear G z₀ L y u v).symm

theorem nullArea_affineMetric_symm (G : Cov2) (z₀ : SpaceTimeModel)
    (L : SpaceTimeModel ≃L[ℝ] SpaceTimeModel)
    (hS : ∀ z i j, G z i j = G z j i) :
    ∀ z i j, nullFluxBoxMetric G z₀ L z i j = nullFluxBoxMetric G z₀ L z j i := by
  intro z i j
  let A := fluxTransferMatrix L.toContinuousLinearMap
  have h : (G (z₀+L z)).transpose = G (z₀+L z) := by
    ext a b
    exact hS _ b a
  have h' : (A.transpose * G (z₀+L z) * A).transpose =
      A.transpose * G (z₀+L z) * A := by
    rw [Matrix.transpose_mul,Matrix.transpose_mul,Matrix.transpose_transpose,h,← Matrix.mul_assoc]
  exact congrArg (fun M : Matrix Ix4 Ix4 ℝ => M j i) h'

theorem nullArea_affineMetric_det_negative (G : Cov2) (z₀ z : SpaceTimeModel)
    (L : SpaceTimeModel ≃L[ℝ] SpaceTimeModel) (h : (G (z₀+L z)).det < 0) :
    (nullFluxBoxMetric G z₀ L z).det < 0 := by
  have hW : (fluxTransferMatrix L.toContinuousLinearMap).det ≠ 0 := by
    rw [fluxTransferMatrix_det]
    exact L.toLinearEquiv.isUnit_det'.ne_zero
  exact lorentzMetric_det_negative _ _ h hW

end
end EMClassification
#print axioms EMClassification.nullArea_affine_writtenIsometry
#print axioms EMClassification.nullArea_affineMetric_symm
#print axioms EMClassification.nullArea_affineMetric_det_negative
