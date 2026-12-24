import TOD6_HORIZON_GENERATOR_UNIFORM_POSITIVE_CLOCK_INVERSE_R2
import Mathlib.Analysis.Calculus.MeanValue

open Set Filter Function
open scoped Topology
namespace EMClassification
noncomputable section

/-- The affine arclength clock is Lipschitz on the range of a
clipped local time parameter with bounded density. This pays the
absolute continuity of the same composed arclength clock. -/
theorem horizon_actual_affine_aux_clock_product_lipschitz
    (F D ρ : ℝ → ℝ) (U S : Set ℝ) (hU : Convex ℝ U)
    (M K : NNReal) (hL : LipschitzOnWith K ρ S)
    (hMap : MapsTo ρ S U) (hD : ∀ z ∈ U, HasDerivAt F (D z) z)
    (hB : ∀ z ∈ U, |D z| ≤ (M:ℝ)) :
    LipschitzOnWith (M*K) (F ∘ ρ) S := by
  have hC : LipschitzOnWith M F U := by
    apply hU.lipschitzOnWith_of_nnnorm_hasFDerivWithin_le
      (fun z hz => (hD z hz).hasFDerivAt.hasFDerivWithinAt)
    intro z hz
    change ‖ContinuousLinearMap.toSpanSingleton ℝ (D z)‖ ≤ (M:ℝ)
    simpa using hB z hz
  exact hC.comp hL hMap

end
end EMClassification
#print axioms EMClassification.horizon_actual_affine_aux_clock_product_lipschitz
