import TOD4_TOD5_S1_ACTUAL_A_TRUE_WEAK_HEIGHT_CONTACT_HAS_THE_ACTIVE_PHYSICAL_ENDPOINT_FULL_JET_WHERE_DIFFERENTIABLE
import Mathlib.Analysis.Calculus.Rademacher

open Set Filter Function Topology MeasureTheory
open scoped Topology
namespace EMClassification.Tod4
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- On the actual positive-width part of the visible screen,
Rademacher gives the whole original weak-height derivative
almost everywhere. At a contact the local extremum forces
that whole derivative to equal the active endpoint derivative.
Thus the physical weak conormal is nonnegative on its own
future cone almost everywhere, without changing charts for
the coordinatewise contact Fubini argument. -/
theorem actualS1_original_weak_height_has_ae_nonnegative_conormal_using_only_the_endpoint_that_is_actually_active
    (μ : Measure E) [Measure.IsAddHaarMeasure μ] (W : Set E) (Wo : IsOpen W)
    (l h r : E→ℝ) (L : ∀ p∈W,DifferentiableAt ℝ l p)
    (R : ∀ p∈W,DifferentiableAt ℝ r p)
    {K : NNReal} (Lip : LipschitzOnWith K h W)
    (bounds : ∀ p∈W,l p≤h p∧h p≤r p)
    (future : E→ℝ→(ℝ×E)→Prop)
    (lower : ∀ p∈W,h p=l p→∀ v,future p (l p) v→0≤v.1-fderiv ℝ l p v.2)
    (upper : ∀ p∈W,h p=r p→∀ v,future p (r p) v→0≤v.1-fderiv ℝ r p v.2)
    (old : ∀ p∈W,l p<h p→h p<r p→∀ v,future p (h p) v→0<v.1-fderiv ℝ h p v.2) :
    ∀ᵐ p ∂(μ.restrict W),DifferentiableAt ℝ h p ∧
      ∀ v,future p (h p) v→0≤v.1-fderiv ℝ h p v.2 := by
  have Z : ∀ᵐ p ∂(μ.restrict W),p∈W := ae_restrict_mem Wo.measurableSet
  filter_upwards [Lip.ae_differentiableWithinAt (μ:=μ) Wo.measurableSet,Z] with p P Y
  have D := P.differentiableAt (Wo.mem_nhds Y)
  have N : ∀ᶠ q in 𝓝 p,l q≤h q∧h q≤r q := (Wo.eventually_mem Y).mono bounds
  have eq := actualS1_full_differential_at_an_actual_positive_gap_contact_is_the_same_active_physical_endpoint_jet
    l r h p (L p Y) (R p Y) D N
  refine ⟨D,fun v V=>?_⟩
  by_cases lz : h p=l p
  · rw [eq.1 lz]
    exact lower p Y lz v (lz ▸ V)
  by_cases rz : h p=r p
  · rw [eq.2 rz]
    exact upper p Y rz v (rz ▸ V)
  exact (old p Y (lt_of_le_of_ne (bounds p Y).1 (fun E=>lz E.symm)) (lt_of_le_of_ne (bounds p Y).2 rz) v V).le

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_original_weak_height_has_ae_nonnegative_conormal_using_only_the_endpoint_that_is_actually_active

