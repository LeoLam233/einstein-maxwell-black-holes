import TOD6_OTHER_END_ACTUAL_SAME_LIP_ALL_TANGENT_CONNECTION_R2
open Set Filter Function
open scoped Topology
namespace EMClassification
noncomputable section
variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem other_end_actual_fixed_linear_label_projection_reads_lip_tangents
    (j : E → X) (P : X →L[ℝ] E) (b : X)
    (hP : ∀ y, P (j y-b) = y) (y : E) (hj : DifferentiableAt ℝ j y) :
    ∀ u, P (fderiv ℝ j y u) = u := by
  have hD := P.hasFDerivAt.comp y (hj.hasFDerivAt.sub_const b)
  have hEq : (fun v => P (j v-b)) = fun v => v := funext hP
  change HasFDerivAt (fun v => P (j v-b)) (P.comp (fderiv ℝ j y)) y at hD
  rw [hEq] at hD
  intro u
  exact congrArg (fun L : E →L[ℝ] E => L u) (hD.unique (hasFDerivAt_id y))

theorem other_end_actual_lip_scalar_zero_germ_annihilates_all_tangents
    (j : E → X) (y : E) (f : X → ℝ)
    (hj : DifferentiableAt ℝ j y) (hf : DifferentiableAt ℝ f (j y))
    (h0 : (f ∘ j) =ᶠ[𝓝 y] fun _ => 0) :
    ∀ u, fderiv ℝ f (j y) (fderiv ℝ j y u) = 0 := by
  have hD := (hf.hasFDerivAt.comp y hj.hasFDerivAt).congr_of_eventuallyEq h0.symm
  intro u
  exact congrArg (fun L : E →L[ℝ] ℝ => L u) (hD.unique (hasFDerivAt_const (0:ℝ) y))

end
end EMClassification
#print axioms EMClassification.other_end_actual_fixed_linear_label_projection_reads_lip_tangents
#print axioms EMClassification.other_end_actual_lip_scalar_zero_germ_annihilates_all_tangents