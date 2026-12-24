import TOD6_OTHER_END_ACTUAL_ORIGINAL_AXIS_ROOT_UNIFORM_SLOPE_R3
import TOD6_OTHER_END_ACTUAL_FIXED_PROJECTION_NATIVE_CARTESIAN_PRODUCT
open Set Filter Function
open scoped Topology ContDiff
namespace EMClassification
noncomputable section

/-- Write one genuine active cut constraint using the *fixed*
Cartesian plane projection chosen for the escaping disk. Its new
height changes only the given axis coordinate. -/
theorem other_end_actual_active_constraint_solves_in_same_fixed_projection
    (P : SpaceModel →L[ℝ] LabelPlane) (E : (LabelPlane × ℝ) ≃L[ℝ] SpaceModel)
    (e x : SpaceModel) (hE : ∀ z, P (E z) = z.1) (he : E (0,1) = e)
    (f : SpaceModel → ℝ) (hf : f x = 0) (hc : ContDiffAt ℝ ∞ f x)
    (hp : 0 < fderiv ℝ f x e) :
    ∃ b : LabelPlane → ℝ, b 0 = 0 ∧ ContDiffAt ℝ ∞ b 0 ∧
      (∀ᶠ y in 𝓝 (0:LabelPlane), f (x+E (y,b y)) = 0) ∧
      (∀ y, P (x+E (y,b y)) = P x+y) ∧
      ∀ w : LabelPlane, fderiv ℝ b 0 w = -fderiv ℝ f x (E (w,0)) / fderiv ℝ f x e := by
  let Q := fun z : LabelPlane × ℝ => x+E z
  let D := f ∘ Q
  have h0 : Q (0,0) = x := by simp [Q]
  have hQ : HasFDerivAt Q E.toContinuousLinearMap (0,0) :=
    (E.toContinuousLinearMap.hasFDerivAt).const_add x
  have hD : ContDiffAt ℝ ∞ D (0,0) := by
    exact (h0.symm ▸ hc).comp _ (contDiffAt_const.add E.contDiff.contDiffAt)
  have hD' : HasFDerivAt f (fderiv ℝ f x) (Q (0,0)) := by
    rw [h0]
    exact (hc.differentiableAt (by simp)).hasFDerivAt
  have hJet := (hD'.comp (0,0) hQ).fderiv
  have hVal : D (0,0) = 0 := by change f (Q (0,0)) = 0; rwa [h0]
  have hPress : 0 < fderiv ℝ D (0,0) (0,1) := by
    rw [hJet,ContinuousLinearMap.comp_apply]
    change 0 < fderiv ℝ f x (E (0,1))
    rwa [he]
  obtain ⟨b,hb,hBc,hZero,hS⟩ :=
    other_end_actual_original_axis_root_has_same_slope D 0 0 hVal hD hPress
  refine ⟨b,hb,hBc,hZero,fun y => ?_,fun w => ?_⟩
  · rw [map_add,hE]
  · have h := hS w
    rw [hJet,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply] at h
    change fderiv ℝ b 0 w = -fderiv ℝ f x (E (w,0)) / fderiv ℝ f x (E (0,1)) at h
    rwa [he] at h

end
end EMClassification
#print axioms EMClassification.other_end_actual_active_constraint_solves_in_same_fixed_projection
