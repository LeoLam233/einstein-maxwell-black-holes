import TOD6_OTHER_END_ACTUAL_COALESCING_CORNER_TRANSVERSE_DERIVATIVE_R2
import TOD6_OTHER_END_ACTUAL_JOINT_CONSTRAINT_KERNEL_PRODUCT
open Set Filter Function
open scoped Topology
namespace EMClassification
noncomputable section
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Produce the actual rank-two transverse right inverse from the two
original normalized rows, including the physical sign coefficients of
the two original defining functions. The output corrects the true span
of the two physical normals rather than using a separately chosen two-plane. -/
theorem other_end_actual_coalescing_two_normals_produce_native_right_inverse
    (A : X →L[ℝ] (ℝ × ℝ)) (v w : X) (s d κ₁ κ₂ : ℝ)
    (hd : 0 < d) (hsmall : d < 1) (hs : d^2 = 2-2*s)
    (h₁ : κ₁ ≠ 0) (h₂ : κ₂ ≠ 0)
    (hv : A v = (κ₁,κ₂*s)) (hw : A w = (κ₁*s,κ₂)) :
    ∃ J : (ℝ × ℝ) →L[ℝ] X, (∀ y, A (J y) = y) ∧
      ∀ y, ∃ a b : ℝ, J y = a • v + b • w := by
  let S := (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight v +
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight w
  let T := A.comp S
  have hT (a b : ℝ) : T (a,b) = (κ₁*(a+b*s),κ₂*(a*s+b)) := by
    change A (a • v+b • w) = _
    rw [map_add,map_smul,map_smul,hv,hw]
    apply Prod.ext
    · change a*κ₁ + b*(κ₁*s) = κ₁*(a+b*s)
      ring
    · change a*(κ₂*s)+b*κ₂ = κ₂*(a*s+b)
      ring
  obtain ⟨U,hU⟩ :=
    other_end_coalescing_original_corner_transverse_derivative_invertible T s d κ₁ κ₂
      hd hsmall hs h₁ h₂ hT
  let J := S.comp U.symm.toContinuousLinearMap
  refine ⟨J,?_,?_⟩
  · intro y
    change T (U.symm y) = y
    rw [← hU]
    exact U.apply_symm_apply y
  · intro y
    exact ⟨(U.symm y).1,(U.symm y).2,rfl⟩

end
end EMClassification
#print axioms EMClassification.other_end_actual_coalescing_two_normals_produce_native_right_inverse

