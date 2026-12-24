import TOD6_HORIZON_SUPPORT_TRANSVERSE
import DOC_ACTUAL_FLOWBOX_LOCAL_INVERSE
import TOD6_AFFINE_GRAPH_POINT_FLUX

open Set Function
open scoped Topology ContDiff
namespace EMClassification
noncomputable section

/-- The actual exponential immersion, after proving timelike
vertical transversality, is a genuine smooth local graph. The
represented graph height is the first coordinate of that same map,
not an unrelated upper barrier. -/
theorem horizon_upper_support_graph_at {W : SpaceModel → SpaceTimeModel}
    {x : SpaceModel} (hW : ContDiffAt ℝ (1+1) W x)
    (hInject : Injective (fderiv ℝ (nullAreaGraphProjection ∘ W) x)) :
    ∃ e : OpenPartialHomeomorph SpaceModel SpaceModel,
      (e : SpaceModel → SpaceModel) = nullAreaGraphProjection ∘ W ∧
      x ∈ e.source ∧ ContDiffAt ℝ (1+1) e.symm ((nullAreaGraphProjection ∘ W) x) ∧
      ∀ a ∈ e.target,
        W (e.symm a) = fluxBoxFrame 1 (by norm_num) (W (e.symm a) 0,a) := by
  let f := nullAreaGraphProjection ∘ W
  have hProj : ContDiff ℝ (1+1) nullAreaGraphProjection := by
    exact nullAreaGraphProjection.contDiff
  have hF : ContDiffAt ℝ (1+1) f x := hProj.contDiffAt.comp x hW
  have hs : Surjective (fderiv ℝ f x) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f:=(fderiv ℝ f x).toLinearMap) rfl).mp hInject
  let L := (LinearEquiv.ofBijective (fderiv ℝ f x).toLinearMap ⟨hInject,hs⟩).toContinuousLinearEquiv
  have hd : HasFDerivAt f L.toContinuousLinearMap x :=
    (hF.differentiableAt (by simp)).hasFDerivAt
  let e := hF.toOpenPartialHomeomorph f hd (by simp)
  refine ⟨e,rfl,hF.mem_toOpenPartialHomeomorph_source hd (by simp),
    hF.to_localInverse hd (by simp),?_⟩
  intro a ha
  have hR : nullAreaGraphProjection (W (e.symm a)) = a := e.right_inv ha
  ext i
  refine Fin.cases ?_ (fun j => ?_) i
  · change _ = 1 * _
    rw [one_mul]
  · have h := congrArg (fun y : SpaceModel => y j) hR
    exact h

end
end EMClassification
#print axioms EMClassification.horizon_upper_support_graph_at

