import NULL_AREA_REGULAR_DET_BRANCH

open Set Filter Function
open scoped Topology ContDiff
namespace EMClassification
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E]

/-- The actual inverse graph branch derivative is exactly the inverse
of the projected beam derivative. This is the derivative of the
chosen chart itself, not a second independent inverse. -/
theorem nullArea_regular_inverse_jet {F : E → E} {e : OpenPartialHomeomorph E E}
    {x : E} (hx : x ∈ e.source) (he : (e : E → E) = F)
    (hF : ContDiffAt ℝ (1+1) F x) (hdet : (fderiv ℝ F x).det ≠ 0) :
    ∃ J : E ≃L[ℝ] E, J.toContinuousLinearMap = fderiv ℝ F x ∧
      HasFDerivAt e.symm J.symm.toContinuousLinearMap (F x) := by
  obtain ⟨J,hJ⟩ := rayFlux_det_exists_equiv (fderiv ℝ F x) hdet
  have htar : F x ∈ e.target := by rw [← he]; exact e.map_source hx
  have hback : e.symm (F x) = x := by rw [← he]; exact e.left_inv hx
  have hf' : HasFDerivAt F J.toContinuousLinearMap x :=
    hJ.symm ▸ (hF.differentiableAt (by decide)).hasFDerivAt
  have hi : ContDiffAt ℝ (1+1) e.symm (F x) := by
    apply e.contDiffAt_symm htar
    · rw [he,hback]; exact hf'
    · rw [he,hback]; exact hF
  have hl : (id : E → E) =ᶠ[𝓝 x] e.symm ∘ F := by
    filter_upwards [e.open_source.eventually_mem hx] with q hq
    change q = e.symm (F q)
    rw [← he,e.left_inv hq]
  have hh := ((hi.differentiableAt (by decide)).hasFDerivAt.comp x hf').congr_of_eventuallyEq hl
  have hRead := hh.unique (hasFDerivAt_id x)
  refine ⟨J,hJ,?_⟩
  have hInv : fderiv ℝ e.symm (F x) = J.symm.toContinuousLinearMap := by
    apply ContinuousLinearMap.ext
    intro v
    obtain ⟨w,rfl⟩ := J.surjective v
    have eq := congrArg (fun Q : E →L[ℝ] E => Q w) hRead
    change fderiv ℝ e.symm (F x) (J w) = w at eq
    simpa only [ContinuousLinearEquiv.coe_coe,ContinuousLinearEquiv.symm_apply_apply] using eq
  rw [← hInv]
  exact (hi.differentiableAt (by decide)).hasFDerivAt

end
end EMClassification
#print axioms EMClassification.nullArea_regular_inverse_jet
