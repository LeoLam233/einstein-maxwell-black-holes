import TOD4_GRAPH_ACTUAL_OUTER_SIGNED_TRUNCATION_TRUE_GRADIENT_R3
import TOD4_S1_ACTUAL_WEAK_HEIGHT_CONTACT_PARTIAL_FUBINI_R4

open Set Filter Function Topology ContinuousLinearMap
open scoped Topology
namespace EMClassification.Tod4
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- At a point of genuine interior differentiability, endpoint
contact needs no separate coordinate-by-coordinate derivative
comparison. The same visible height is trapped between its
two original smooth bounds; subtracting the active endpoint
has a local extremum and its whole Fréchet derivative vanishes.
This leaves the original a.e. weak-derivative construction
at nonsmooth points unchanged. -/
theorem actualS1_full_differential_at_an_actual_positive_gap_contact_is_the_same_active_physical_endpoint_jet
    (l r h : E→ℝ) (p : E)
    (L : DifferentiableAt ℝ l p) (R : DifferentiableAt ℝ r p) (H : DifferentiableAt ℝ h p)
    (trap : ∀ᶠ x in 𝓝 p,l x≤h x∧h x≤r x) :
    (h p=l p→fderiv ℝ h p=fderiv ℝ l p) ∧
      (h p=r p→fderiv ℝ h p=fderiv ℝ r p) := by
  constructor
  · intro J
    have minW : IsLocalMin (h-l) p := by
      filter_upwards [trap] with x X
      change h p-l p≤h x-l x
      rw [J,sub_self]
      exact sub_nonneg.mpr X.1
    have E := minW.fderiv_eq_zero
    have D := H.hasFDerivAt.sub L.hasFDerivAt
    rw [D.fderiv] at E
    exact sub_eq_zero.mp E
  · intro J
    have minW : IsLocalMin (r-h) p := by
      filter_upwards [trap] with x X
      change r p-h p≤r x-h x
      rw [J,sub_self]
      exact sub_nonneg.mpr X.2
    have E := minW.fderiv_eq_zero
    have D := R.hasFDerivAt.sub H.hasFDerivAt
    rw [D.fderiv] at E
    exact (sub_eq_zero.mp E).symm

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_full_differential_at_an_actual_positive_gap_contact_is_the_same_active_physical_endpoint_jet

