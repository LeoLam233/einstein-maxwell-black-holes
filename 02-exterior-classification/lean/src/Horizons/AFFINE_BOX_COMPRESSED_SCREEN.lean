import TOD6_HORIZON_ACTUAL_EXP_ORIENTED_PROJECTION
import TOD6_HORIZON_ACTUAL_COMPRESSED_NULL_SECOND_R2
import TOD6_HORIZON_CONORMAL_SIGN_LOCAL

open Set Filter Function
open scoped Topology ContDiff
namespace EMClassification
noncomputable section

/-- Original metric pairings of the very same surface are unchanged
when read in the physically oriented affine graph box. -/
theorem horizon_affine_box_immersionMetric
    (G : Cov2) (z : SpaceTimeModel) (L : SpaceTimeModel ≃L[ℝ] SpaceTimeModel)
    (W : SpaceModel → SpaceTimeModel) (x : SpaceModel)
    (hW : DifferentiableAt ℝ W x) (a b : SpaceModel) :
    let W' := fun y => L.symm (W y-z)
    immersionMetric (nullFluxBoxMetric G z L) W' x a b =
      immersionMetric G W x a b := by
  dsimp only
  let W' := fun y => L.symm (W y-z)
  have hD : HasFDerivAt W' (L.symm.toContinuousLinearMap.comp (fderiv ℝ W x)) x :=
    L.symm.toContinuousLinearMap.hasFDerivAt.comp x (hW.hasFDerivAt.sub_const z)
  have hBack : z+L (W' x) = W x := by
    change z+L (L.symm (W x-z)) = W x
    rw [L.apply_symm_apply]
    abel
  change immersionMetric (nullFluxBoxMetric G z L) W' x a b = _
  unfold immersionMetric
  rw [hD.fderiv,nullFluxBoxMetric_bilinear,hBack]
  simp only [ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe,L.apply_symm_apply]

/-- Direct read of the true screen weights and null row after the
affine change to the same oriented support chart. -/
theorem horizon_affine_box_compressed_screen
    {G : Cov2} {O : Set SpaceTimeModel} {z z' : SpaceTimeModel}
    (A : ActualChartIVP G O z) (L : SpaceTimeModel ≃L[ℝ] SpaceTimeModel)
    (U V : SpaceTimeModel) (W : SpaceModel → SpaceTimeModel)
    (x : SpaceModel) (hW : DifferentiableAt ℝ W x) :
    let j := fun y => A.exp (z,horizonScreenParameterCLM 0 U V y)
    let W' := fun y => L.symm (W y-z')
    let G' := nullFluxBoxMetric G z' L
    let R := horizonScreenCompression 0
    DifferentiableAt ℝ j (R x) →
    (∀ a b, immersionMetric G W x a b = immersionMetric G j x a b) →
    ∀ a b, immersionMetric G' W' x a b = immersionMetric G j (R x) (R a) (R b) := by
  dsimp only
  intro hd hEq a b
  let j := fun y => A.exp (z,horizonScreenParameterCLM 0 U V y)
  let R := horizonScreenCompression 0
  have hC : j = j ∘ R := horizon_source_exp_collapsed_parameter A U V
  exact (horizon_affine_box_immersionMetric G z' L W x hW a b).trans
    ((hEq a b).trans (horizon_exp_compressed_metric_project G j x R
      (Eventually.of_forall fun _ => congrFun hC _) hd a b))

end
end EMClassification
#print axioms EMClassification.horizon_affine_box_immersionMetric
#print axioms EMClassification.horizon_affine_box_compressed_screen
