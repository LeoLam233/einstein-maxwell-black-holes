import TOD6_HORIZON_ACTUAL_CORNER_AFFINE_CONNECTION_TRANSPORT_R2
import TOD6_HORIZON_ACTUAL_FULL_HESSIAN_COMP_CHAIN_R2

open Set Filter Function
open scoped Topology ContDiff
namespace EMClassification
noncomputable section

/-- The affine translation in the actual old horizon chart has zero
Hessian, but the actual chart transition generally has a nonzero
Hessian. These are the same jets used in the Christoffel identity. -/
theorem horizon_corner_affine_postcompose_exact_two_jets
    (R : SpaceTimeModel → SpaceTimeModel) (x z : SpaceTimeModel)
    (L : SpaceTimeModel ≃L[ℝ] SpaceTimeModel)
    (hR : ContDiffAt ℝ (1+1) R x)
    (hNear : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ R y) :
    let a := fun y => L.symm (R y-z)
    (∀ v, L (fderiv ℝ a x v) = fderiv ℝ R x v) ∧
    ∀ u v, L (fderiv ℝ (fderiv ℝ a) x u v) = fderiv ℝ (fderiv ℝ R) x u v := by
  dsimp only
  let B := L.symm.toContinuousLinearMap
  let A := fun y : SpaceTimeModel => B (y-z)
  have hA (y : SpaceTimeModel) : HasFDerivAt A B y := by
    have he : A = fun w => B w-B z := funext fun w => B.map_sub w z
    rw [he]
    exact (B.hasFDerivAt (x:=y)).sub_const (B z)
  have hAl : fderiv ℝ A = fun _ => B := funext fun y => (hA y).fderiv
  have hAC : ContDiffAt ℝ (1+1) A (R x) :=
    B.contDiff.contDiffAt.comp _ (contDiffAt_id.sub contDiffAt_const)
  have hChain : ∀ᶠ y in 𝓝 x, fderiv ℝ (A ∘ R) y =
      (fderiv ℝ A (R y)).comp (fderiv ℝ R y) := by
    filter_upwards [hNear] with y hy
    rw [hAl]
    exact ((hA (R y)).comp y hy.hasFDerivAt).fderiv
  refine ⟨?_,?_⟩
  · intro v
    change L (fderiv ℝ (A ∘ R) x v) = _
    rw [hChain.self_of_nhds,hAl]
    exact L.apply_symm_apply _
  · intro u v
    change L (fderiv ℝ (fderiv ℝ (A ∘ R)) x u v) = _
    rw [horizon_actual_full_hessian_comp_chain A R x u v hAC hR hChain,hAl,
      fderiv_const_apply]
    simp only [zero_apply,zero_add]
    exact L.apply_symm_apply _

end
end EMClassification
#print axioms EMClassification.horizon_corner_affine_postcompose_exact_two_jets
