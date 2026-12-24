import TOD6_OTHER_END_ACTUAL_SAME_IMMERSION_SIGNED_SCALAR_HESSIAN_R2
open Set Filter Function
open scoped Topology ContDiff
namespace EMClassification
noncomputable section
variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The signed extension on the actual smooth sheet has zero ambient
covariant Hessian in its tangent directions, including the common lip
where the continuation's second jet is known to be totally geodesic. -/
theorem other_end_actual_totally_geodesic_sheet_signed_tangent_hessian
    (S : E → X) (f : X → ℝ) (x w u : E) (Γ : X)
    (hS : ContDiffAt ℝ (1+1) S x) (hf : ContDiffAt ℝ (1+1) f (S x))
    (hZero : (f ∘ S) =ᶠ[𝓝 x] (fun _ => 0))
    (hTG : fderiv ℝ f (S x) (fderiv ℝ (fderiv ℝ S) x w u + Γ) = 0) :
    fderiv ℝ (fderiv ℝ f) (S x) (fderiv ℝ S x w) (fderiv ℝ S x u) =
      fderiv ℝ f (S x) Γ := by
  have hZ : (fderiv ℝ (f ∘ S)) =ᶠ[𝓝 x] (fun _ => 0) := by
    obtain ⟨U,hU,hOp,hx⟩ := _root_.mem_nhds_iff.mp hZero
    filter_upwards [hOp.mem_nhds hx] with y hy
    have h : (f ∘ S) =ᶠ[𝓝 y] (fun _ => 0) := Filter.Eventually.mono (hOp.mem_nhds hy) (fun _ hz => hU hz)
    rw [h.fderiv_eq]
    simp
  have hz : fderiv ℝ (fderiv ℝ (f ∘ S)) x =
      fderiv ℝ (fun _ : E => (0 : E →L[ℝ] ℝ)) x := hZ.fderiv_eq
  have hz0 : fderiv ℝ (fderiv ℝ (f ∘ S)) x = 0 := by simpa using hz
  have he := congrArg (fun z : E →L[ℝ] (E →L[ℝ] ℝ) => z w u) hz0
  have h := other_end_actual_scalar_hessian_on_same_marked_immersion S f x w u hS hf
  simp only [zero_apply] at he
  rw [he] at h
  rw [map_add] at hTG
  linarith only [h,hTG]

end
end EMClassification
#print axioms EMClassification.other_end_actual_totally_geodesic_sheet_signed_tangent_hessian