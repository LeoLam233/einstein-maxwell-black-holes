import TOD6_OTHER_END_ACTUAL_NATIVE_CORNER_REAL_PARAMETER_R3
open Set Filter Function
open scoped Topology ContDiff
namespace EMClassification
noncomputable section

/-- The same real corner parameter is an immersion at each smooth
point. Its actual native covector evaluates its velocity to one,
which permits the positive induced length change. -/
theorem other_end_actual_real_corner_has_nonzero_readback_velocity
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (ell : X →L[ℝ] ℝ) (c : ℝ → X) (t : ℝ)
    (hc : ContDiffAt ℝ ∞ c t) (hRead : ∀ s, ell (c s) = s) :
    ell (fderiv ℝ c t 1) = 1 ∧ fderiv ℝ c t 1 ≠ 0 := by
  have hDc := (hc.differentiableAt (by simp)).hasFDerivAt
  have h := (ell.hasFDerivAt.comp t hDc).fderiv
  have hEq : ell ∘ c = id := funext hRead
  rw [hEq, fderiv_id] at h
  have h1 : ell (fderiv ℝ c t 1) = 1 := by
    have hAt := congrArg (fun L : ℝ →L[ℝ] ℝ => L 1) h.symm
    exact hAt
  refine ⟨h1,?_⟩
  intro hz
  rw [hz,map_zero] at h1
  exact zero_ne_one h1

end
end EMClassification
#print axioms EMClassification.other_end_actual_real_corner_has_nonzero_readback_velocity