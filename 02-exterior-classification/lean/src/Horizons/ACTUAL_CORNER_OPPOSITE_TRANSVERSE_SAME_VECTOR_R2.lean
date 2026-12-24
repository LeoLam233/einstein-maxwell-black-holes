import TOD6_HORIZON_ACTUAL_CORNER_ORIGINAL_TRANSVERSE_PLANE_FINRANK

open Set Filter Function
open scoped RealInnerProductSpace
namespace EMClassification
noncomputable section

theorem original_corner_transverse_plane_neg_same (e : SpaceModel) :
    OriginalCornerTransversePlane (-e) = OriginalCornerTransversePlane e := by
  ext x
  change inner ℝ (-e) x = 0 ↔ inner ℝ e x = 0
  rw [inner_neg_left,neg_eq_zero]

/-- Change only the sign of the axis, preserving every actual
transverse vector as a vector in the same physical space. -/
def originalCornerOppositeTransverse
    (e e' : SpaceModel) (h : e' = -e) :
    OriginalCornerTransversePlane e ≃L[ℝ] OriginalCornerTransversePlane e' := by
  have hEq : OriginalCornerTransversePlane e = OriginalCornerTransversePlane e' := by
    rw [h,original_corner_transverse_plane_neg_same]
  let f : OriginalCornerTransversePlane e →ₗ[ℝ] OriginalCornerTransversePlane e' :=
    { toFun := fun y => ⟨y.val,hEq ▸ y.property⟩
      map_add' := fun _ _ => Subtype.ext rfl
      map_smul' := fun _ _ => Subtype.ext rfl }
  have hf : Bijective f := ⟨fun _ _ hh => Subtype.ext (congrArg (fun v : OriginalCornerTransversePlane e' => (v:SpaceModel)) hh),
    fun y => ⟨⟨y.val,hEq.symm ▸ y.property⟩,Subtype.ext rfl⟩⟩
  exact (LinearEquiv.ofBijective f hf).toContinuousLinearEquiv

theorem original_corner_opposite_transverse_same_vector
    (e e' : SpaceModel) (h : e' = -e) (y : OriginalCornerTransversePlane e) :
    ((originalCornerOppositeTransverse e e' h y : OriginalCornerTransversePlane e') : SpaceModel) = (y:SpaceModel) :=
  rfl

end
end EMClassification
#print axioms EMClassification.original_corner_transverse_plane_neg_same
#print axioms EMClassification.original_corner_opposite_transverse_same_vector
