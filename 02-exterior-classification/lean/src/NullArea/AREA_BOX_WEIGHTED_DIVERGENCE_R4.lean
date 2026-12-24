import NULL_AREA_ACTUAL_BOX_METRIC
import NULL_AREA_ACTUAL_WEIGHTED_DIVERGENCE_R3

open Set Filter Function
open scoped Topology BigOperators
namespace EMClassification
noncomputable section

/-- The local proof may move to true affine timelike box coordinates.
The actual Levi-Civita divergence in that chart, multiplied by its
own volume factor, is just the sum of the four weighted coordinate
derivatives. The metric has not been changed or frozen. -/
theorem nullFluxBox_weighted_divergence (G : Cov2) (z₀ z : SpaceTimeModel)
    (P : SpaceTimeModel ≃L[ℝ] SpaceTimeModel) (V : SpaceTimeModel → SpaceTimeModel)
    (hG : MetricJetAt G (z₀+P z)) (hs : (G (z₀+P z)).transpose = G (z₀+P z))
    (hdet : (G (z₀+P z)).det < 0)
    (hV : ∀ i, DifferentiableAt ℝ (fun y => V y i) z) :
    let B := nullFluxBoxMetric G z₀ P
    chartWeightedDivergence (chartVolumeDensity B) V z =
      chartVolumeDensity B z * chartVectorDivergence B V z := by
  let B := nullFluxBoxMetric G z₀ P
  let W := fluxTransferMatrix P.toContinuousLinearMap
  let U : SpaceTimeModel → SpaceTimeModel := fun y => z₀+P y
  have hU : DifferentiableAt ℝ U z := P.toContinuousLinearMap.differentiableAt.const_add _
  have hB : MetricJetAt B z := by
    intro i j
    change DifferentiableAt ℝ (fun y => (W.transpose * G (U y) * W) i j) z
    simp only [Matrix.mul_apply,Matrix.transpose_apply]
    apply DifferentiableAt.fun_sum
    intro a _
    apply DifferentiableAt.mul_const
    apply DifferentiableAt.fun_sum
    intro b _
    exact (((hG b a).comp z hU).const_mul (W b i))
  have hS : (B z).transpose = B z := by
    change (W.transpose * G (z₀ + P z) * W).transpose = W.transpose * G (z₀ + P z) * W
    rw [Matrix.transpose_mul,Matrix.transpose_mul,Matrix.transpose_transpose,hs,← Matrix.mul_assoc]
  have hW : W.det ≠ 0 := by
    rw [fluxTransferMatrix_det]
    exact P.toLinearEquiv.isUnit_det'.ne_zero
  have hd : (B z).det < 0 := lorentzMetric_det_negative _ _ hdet hW
  exact chartVolume_weighted_actual B V z hB hS hd hV

end
end EMClassification
#print axioms EMClassification.nullFluxBox_weighted_divergence
