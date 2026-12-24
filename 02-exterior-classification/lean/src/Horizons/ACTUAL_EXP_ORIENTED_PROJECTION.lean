import NULL_AREA_ACTUAL_BOX_PAIR_R2
import TOD6_HORIZON_SUPPORT_PROJECTION_PHYSICAL_R3

open Set Filter Function
open scoped Topology ContDiff
namespace EMClassification
noncomputable section

/-- Shrinking a true exponential support into the oriented affine
graph box preserves the sign of its induced metric and gives the
injective projected derivative there. -/
theorem horizon_actual_exp_projection_in_oriented_box
    (G : Cov2) (z₀ : SpaceTimeModel) (L : SpaceTimeModel ≃L[ℝ] SpaceTimeModel)
    {W : SpaceModel → SpaceTimeModel} {x : SpaceModel}
    (hW : DifferentiableAt ℝ W x)
    (hI : Injective (fderiv ℝ W x))
    (hT : chartB G (W x) (L (eAxis 0)) (L (eAxis 0)) < 0)
    (hN : ∀ v, 0 ≤ chartB G (W x) (fderiv ℝ W x v) (fderiv ℝ W x v)) :
    let W' := fun y => L.symm (W y-z₀)
    Injective (fderiv ℝ (nullAreaGraphProjection ∘ W') x) := by
  let W' := fun y => L.symm (W y-z₀)
  let G' := nullFluxBoxMetric G z₀ L
  have hD := L.symm.toContinuousLinearMap.hasFDerivAt.comp x (hW.hasFDerivAt.sub_const z₀)
  have hD' : HasFDerivAt W' (L.symm.toContinuousLinearMap.comp (fderiv ℝ W x)) x := hD
  have hBack : z₀+L (W' x) = W x := by
    change z₀+L (L.symm (W x-z₀)) = _
    rw [L.apply_symm_apply]
    abel
  apply horizon_exponential_graph_projection_derivative G' hD'.differentiableAt
  · rw [hD'.fderiv]
    exact L.symm.injective.comp hI
  · rw [nullFluxBoxMetric_bilinear,hBack]
    exact hT
  · intro v
    rw [nullFluxBoxMetric_bilinear,hBack,hD'.fderiv]
    simp only [ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe,L.apply_symm_apply]
    exact hN v

end
end EMClassification
#print axioms EMClassification.horizon_actual_exp_projection_in_oriented_box

