import TOD2_WEDGE_ORIGINAL_TWO_SHEET_COMMON_TANGENT

open Function
namespace EMClassification
noncomputable section
variable {Y V : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The common actual tangent representation for a corner is preserved
by any covariant Hessian vector that belongs to both original sheet
tangents. This is the local total-geodesic read after the two same
physical chain rules, without assuming an independent corner tangent. -/
theorem horizon_corner_covariant_second_vector_joint_tangent
    (A : (ℝ × (Y × ℝ)) ≃L[ℝ] V)
    (plus minus : (Y × ℝ) →L[ℝ] ℝ) (dz dt : Y →L[ℝ] ℝ)
    (hP : ∀ u : Y, plus (u,dz u) = dt u)
    (hM : ∀ u : Y, minus (u,dz u) = dt u)
    (hV : plus (0,1) ≠ minus (0,1)) (w : V)
    (hKwP : (A.symm w).1 = plus (A.symm w).2)
    (hKwM : (A.symm w).1 = minus (A.symm w).2) :
    ∃ u : Y, A (dt u,(u,dz u)) = w := by
  let r := A.symm w
  let u := r.2.1
  have h := CornerHessian.original_corner_two_sheet_conormals_read_common_tangent
    plus minus dz dt hP hM hV u r.2.2 r.1 hKwP hKwM
  have hr : (dt u,(u,dz u)) = r :=
    Prod.ext (congrArg Prod.snd h).symm
      (Prod.ext rfl (congrArg Prod.fst h).symm)
  exact ⟨u,(congrArg A hr).trans (A.apply_symm_apply w)⟩

end
end EMClassification
#print axioms EMClassification.horizon_corner_covariant_second_vector_joint_tangent
