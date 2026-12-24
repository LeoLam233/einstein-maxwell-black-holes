import Mathlib.Analysis.Normed.Module.FiniteDimension
open Set Function
namespace EMClassification
noncomputable section
variable {X Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- Put the simultaneous genuine constraint rows into one fixed
product chart of the native cut, using their actual transverse
right inverse. The remaining variable is exactly the common
physical kernel; no arbitrarily selected line replaces it. -/
theorem other_end_actual_joint_constraint_right_inverse_gives_same_kernel_product
    (A : X →L[ℝ] Z) (J : Z →L[ℝ] X) (hJ : ∀ z, A (J z) = z) :
    ∃ E : X ≃L[ℝ] (A.ker × Z),
      (∀ x, (E x).2 = A x) ∧
      (∀ x, (E x).1.val = x-J (A x)) ∧
      (∀ z, E.symm (0,z) = J z) := by
  let K := A.ker
  let V := ContinuousLinearMap.id ℝ X - J.comp A
  have hv : ∀ x, V x ∈ K := by
    intro x
    change A (x-J (A x)) = 0
    rw [map_sub,hJ,sub_self]
  let F : X →L[ℝ] K × Z := (V.codRestrict K hv).prod A
  let G : K × Z →L[ℝ] X :=
    K.subtypeL.comp (ContinuousLinearMap.fst ℝ K Z) +
      J.comp (ContinuousLinearMap.snd ℝ K Z)
  have hL (x : X) : G (F x) = x := by
    change (x-J (A x))+J (A x) = x
    exact sub_add_cancel _ _
  have hR (z : K × Z) : F (G z) = z := by
    change (⟨z.1.val+J z.2-J (A (z.1.val+J z.2)),_⟩,A (z.1.val+J z.2)) = z
    have hA : A (z.1.val+J z.2) = z.2 := by
      rw [map_add,hJ]
      have h0 : A z.1.val = 0 := z.1.property
      rw [h0,zero_add]
    refine Prod.ext (Subtype.ext ?_) hA
    change z.1.val+J z.2-J (A (z.1.val+J z.2)) = z.1.val
    rw [hA,add_sub_cancel_right]
  let E := ContinuousLinearEquiv.equivOfInverse F G hL hR
  refine ⟨E,fun _ => rfl,fun _ => rfl,?_⟩
  intro z
  change 0+J z = _
  exact zero_add _

end
end EMClassification
#print axioms EMClassification.other_end_actual_joint_constraint_right_inverse_gives_same_kernel_product
