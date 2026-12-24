import NULL_AREA_ACTUAL_VOLUME_RECHART_R5
import GEODESIC_ACTUAL_NORMAL_ENERGY
import Mathlib.LinearAlgebra.Matrix.Trace

open Set Filter Function
open scoped Topology BigOperators
namespace EMClassification
noncomputable section

def chartCovariantVectorSlot (G : Cov2) (V : SpaceTimeModel → SpaceTimeModel)
    (z : SpaceTimeModel) : SpaceTimeModel →L[ℝ] SpaceTimeModel :=
  fderiv ℝ V z + (ContinuousLinearMap.apply ℝ SpaceTimeModel (V z)).comp (chartGamma G z)

theorem chartCovariantVectorSlot_apply (G : Cov2) (V : SpaceTimeModel → SpaceTimeModel)
    (z u : SpaceTimeModel) :
    chartCovariantVectorSlot G V z u = fderiv ℝ V z u + chartGamma G z u (V z) := rfl

theorem chartVectorDivergence_isTrace (G : Cov2) (V : SpaceTimeModel → SpaceTimeModel)
    (z : SpaceTimeModel) (hV : DifferentiableAt ℝ V z) :
    chartVectorDivergence G V z =
      (fluxTransferMatrix (chartCovariantVectorSlot G V z)).trace := by
  unfold chartVectorDivergence Matrix.trace
  apply Finset.sum_congr rfl
  intro i _
  change _ = fluxTransferMatrix (chartCovariantVectorSlot G V z) i i
  rw [fluxTransferMatrix_apply]
  change chartPartial (fun y => V y i) z i + (∑ j, christoffel G z i i j * V z j) =
    (fderiv ℝ V z (eAxis i) + chartGamma G z (eAxis i) (V z)) i
  rw [show (fderiv ℝ V z (eAxis i) + chartGamma G z (eAxis i) (V z)) i =
    fderiv ℝ V z (eAxis i) i + chartGamma G z (eAxis i) (V z) i from rfl]
  have hh : chartGamma G z (eAxis i) (V z) i = ∑ j, christoffel G z i i j * V z j := by
    rw [chartGamma_coord]
    have he (a b : Ix4) : eAxis a b = if b=a then 1 else 0 := rfl
    simp [he,mul_ite]
  rw [hh]
  have hf := (axisRead i).hasFDerivAt.comp z hV.hasFDerivAt
  rw [chartPartial]
  change fderiv ℝ (axisRead i ∘ V) z (eAxis i) + _ = _
  rw [hf.fderiv]
  rfl

theorem fluxTransferMatrix_comp (P Q : SpaceTimeModel →L[ℝ] SpaceTimeModel) :
    fluxTransferMatrix (P.comp Q) = fluxTransferMatrix P * fluxTransferMatrix Q := by
  unfold fluxTransferMatrix
  exact LinearMap.toMatrix_comp _ _ _ _ _

theorem chartVectorDivergence_of_covariant_conjugate
    (G G' : Cov2) (V V' : SpaceTimeModel → SpaceTimeModel) (z z' : SpaceTimeModel)
    (hV : DifferentiableAt ℝ V z) (hV' : DifferentiableAt ℝ V' z')
    (J : SpaceTimeModel ≃L[ℝ] SpaceTimeModel)
    (hC : ∀ w, chartCovariantVectorSlot G' V' z' (J w) =
      J (chartCovariantVectorSlot G V z w)) :
    chartVectorDivergence G' V' z' = chartVectorDivergence G V z := by
  let A := chartCovariantVectorSlot G V z
  let B := chartCovariantVectorSlot G' V' z'
  have hB : B = (J.toContinuousLinearMap.comp A).comp J.symm.toContinuousLinearMap := by
    ext w i
    have hh := hC (J.symm w)
    rw [ContinuousLinearEquiv.apply_symm_apply] at hh
    change (B w) i = (J (A (J.symm w))) i
    exact congrArg (fun u : SpaceTimeModel => u i) hh
  have hJ : fluxTransferMatrix J.symm.toContinuousLinearMap *
      fluxTransferMatrix J.toContinuousLinearMap = 1 := by
    rw [← fluxTransferMatrix_comp]
    change LinearMap.toMatrix _ _ _ = 1
    rw [show (J.symm.toContinuousLinearMap.comp J.toContinuousLinearMap).toLinearMap = LinearMap.id from
      LinearMap.ext J.symm_apply_apply,LinearMap.toMatrix_id]
  rw [chartVectorDivergence_isTrace G V z hV,chartVectorDivergence_isTrace G' V' z' hV']
  change (fluxTransferMatrix B).trace = (fluxTransferMatrix A).trace
  rw [hB,fluxTransferMatrix_comp,fluxTransferMatrix_comp,Matrix.trace_mul_comm,← Matrix.mul_assoc,hJ,one_mul]

end
end EMClassification
#print axioms EMClassification.chartVectorDivergence_isTrace
#print axioms EMClassification.chartVectorDivergence_of_covariant_conjugate
