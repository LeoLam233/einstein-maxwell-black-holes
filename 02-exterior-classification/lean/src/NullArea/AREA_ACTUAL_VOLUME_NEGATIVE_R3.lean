import NULL_AREA_ACTUAL_VOLUME_RECHART_R5
import DOC_ACTUAL_NULL_ENERGY_CORE_R2

open Set Filter Function
open scoped Topology Manifold BigOperators
namespace EMClassification
noncomputable section

variable {M : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]

/-- The actual Lorentz chart matrix has strictly negative determinant
at every chart point, using the original pointwise signature. -/
theorem actualWritten_lorentz_det_negative (g : MetricField M) (hL : LorentzSignature g)
    (p : M) {z : SpaceTimeModel} (hz : z ∈ (extChartAt STModel p).target) :
    (coordTensor g p z).det < 0 := by
  let y := (extChartAt STModel p).symm z
  let J := mfderiv STModel STModel (extChartAt STModel p).symm z
  obtain ⟨A,hA⟩ := hL y
  let L : SpaceTimeModel →L[ℝ] SpaceTimeModel := A.toContinuousLinearMap.comp J
  have hbJ : Function.Bijective J := actualWrittenInverseDerivative_bijective p z hz
  let E := (LinearEquiv.ofBijective L.toLinearMap (A.bijective.comp hbJ)).toContinuousLinearEquiv
  let δ (i : Ix4) : ℝ := if i=0 then -1 else 1
  let D : Cov2 := fun _ => Matrix.diagonal δ
  have hD : (D z).det = -1 := by
    change (Matrix.diagonal δ).det = -1
    rw [Matrix.det_diagonal,Fin.prod_univ_succ]
    simp [δ]
  have hm : coordTensor g p z = (fluxTransferMatrix L).transpose * D z * fluxTransferMatrix L := by
    ext i j
    rw [fluxTransferMatrix_pair,← chartB_axes (coordTensor g p) z i j,chartB_physical,hA,chartB_eval]
    simp only [D,Matrix.diagonal_apply,ite_mul,zero_mul]
    change -(L (eAxis i) 0 * L (eAxis j) 0) +
      (∑ a : Fin 3, L (eAxis i) a.succ * L (eAxis j) a.succ) = _
    simp [δ,Fin.sum_univ_succ]
  rw [hm]
  refine lorentzMetric_det_negative _ _ (by rw [hD]; norm_num) ?_
  rw [fluxTransferMatrix_det]
  exact E.toLinearEquiv.isUnit_det'.ne_zero

end
end EMClassification
#print axioms EMClassification.actualWritten_lorentz_det_negative
