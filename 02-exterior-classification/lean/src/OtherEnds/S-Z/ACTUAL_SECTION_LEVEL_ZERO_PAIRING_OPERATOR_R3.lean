import TOD6_OTHER_END_ACTUAL_SECTION_PAIRING_OPERATOR_PRICE
open Set Filter
open scoped Topology
namespace EMClassification
noncomputable section

/-- The two test directions in a projected branch are actual tangents:
differentiate the same signed zero identity, including on the smooth
continuation through a physical corner. -/
theorem other_end_actual_section_level_zero_pays_pairing_operator
    {Y V : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (A : Y → V) (F s : V → ℝ) (p : Y)
    (hA : DifferentiableAt ℝ A p) (hF : DifferentiableAt ℝ F (A p))
    (hS : DifferentiableAt ℝ s (A p))
    (hZero : (s ∘ A) =ᶠ[𝓝 p] (fun _ => (0:ℝ)))
    (L M : ℝ) (hL : 0 ≤ L) (hM : 0 ≤ M)
    (hNorm : ‖fderiv ℝ A p‖ ≤ L)
    (hPrice : ∀ v, fderiv ℝ s (A p) v = 0 → |fderiv ℝ F (A p) v| ≤ M * ‖v‖) :
    ‖fderiv ℝ (F ∘ A) p‖ ≤ M * L := by
  refine other_end_actual_section_pairing_operator_price A F p (fderiv ℝ s (A p))
    hA hF L M hL hM hNorm (fun v => ?_) hPrice
  have hChain := (hS.hasFDerivAt.comp p hA.hasFDerivAt).fderiv
  have h0 : fderiv ℝ (s ∘ A) p = 0 := by
    rw [hZero.fderiv_eq]
    have hc : HasFDerivAt (fun _ : Y => (0:ℝ)) (0 : Y →L[ℝ] ℝ) p := by fun_prop
    exact hc.fderiv
  have h := congrArg (fun d : Y →L[ℝ] ℝ => d v) (hChain.symm.trans h0)
  exact h

end
end EMClassification
#print axioms EMClassification.other_end_actual_section_level_zero_pays_pairing_operator
