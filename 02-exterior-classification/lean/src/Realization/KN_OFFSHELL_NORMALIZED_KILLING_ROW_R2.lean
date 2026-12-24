import TOD2_REALIZATION_KN_ORIGINAL_ORIENTED_COFRAME_R4

/-! Exact original Killing one-form (same real metric and T=∂τ),
rather than a complex Killing form supplied as an off-shell hypothesis. -/
namespace EMClassification.KNConverse
open scoped BigOperators
noncomputable section
set_option autoImplicit false

theorem kn_offshell_normalized_original_true_killing_row
    (P:Parameters) (massOne:P.M=1) (r s:ℝ) (h:sigma P r s≠0)
    (j:Fin 4) :
    knSamePhysicalMetric (radialA P r) P.spin s (radialDelta P r) (sigma P r s) 0 j=
      -(if j=0 then 1 else 0)+(2*r-P.charge^2)*
        ((sigma P r s)⁻¹*knOrientedPhaseCoframe (radialA P r) P.spin s 0 j) := by
  fin_cases j <;>
    simp [knSamePhysicalMetric,knOrientedPhaseCoframe,Matrix.transpose_apply,Matrix.mul_apply,Fin.sum_univ_four,
      div_eq_mul_inv] <;>
    field_simp [h] <;>
    unfold radialDelta <;> (try unfold sigma) <;> (try unfold radialA) <;> rw [massOne] <;> ring

end
end EMClassification.KNConverse
#print axioms EMClassification.KNConverse.kn_offshell_normalized_original_true_killing_row
