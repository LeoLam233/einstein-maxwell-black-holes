import TOD6_AFFINE_GRAPH_POINT_FLUX
import TOD6_HORIZON_SUPPORT_TRANSVERSE
import TOD6_HORIZON_LORENTZ_GRAM_CONTINUOUS_R7

open Set Function
open scoped Topology ContDiff
namespace EMClassification
noncomputable section

/-- The kernel of the actual graph-base projection is exactly the
vertical axis used in the physical Lorentz graph boxes. -/
theorem horizon_graphProjection_zero_vertical (z : SpaceTimeModel)
    (hz : nullAreaGraphProjection z = 0) :
    z = z 0 • eAxis 0 := by
  ext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [eAxis]
  · have h : nullAreaGraphProjection z j = (0 : SpaceModel) j := congrArg (fun y : SpaceModel => y j) hz
    rw [nullAreaGraphProjection_apply] at h
    simpa [eAxis] using h

/-- With the original causal sign on the vertical, the actual
exponential support parameter has injective spatial differential. -/
theorem horizon_exponential_graph_projection_derivative
    (G : Cov2) {W : SpaceModel → SpaceTimeModel} {x : SpaceModel}
    (hW : DifferentiableAt ℝ W x)
    (hI : Injective (fderiv ℝ W x))
    (hT : chartB G (W x) (eAxis 0) (eAxis 0) < 0)
    (hN : ∀ v, 0 ≤ chartB G (W x) (fderiv ℝ W x v) (fderiv ℝ W x v)) :
    Injective (fderiv ℝ (nullAreaGraphProjection ∘ W) x) := by
  have hD : HasFDerivAt (nullAreaGraphProjection ∘ W)
      (nullAreaGraphProjection.comp (fderiv ℝ W x)) x :=
    nullAreaGraphProjection.hasFDerivAt.comp x hW.hasFDerivAt
  rw [hD.fderiv]
  exact horizon_upper_support_projection_injective
    (horizonForgetBilinear (chartB G (W x)))
    (fderiv ℝ W x).toLinearMap nullAreaGraphProjection.toLinearMap (eAxis 0) hI hT
    (fun z hz => ⟨z 0,horizon_graphProjection_zero_vertical z hz⟩) hN

end
end EMClassification
#print axioms EMClassification.horizon_graphProjection_zero_vertical
#print axioms EMClassification.horizon_exponential_graph_projection_derivative

