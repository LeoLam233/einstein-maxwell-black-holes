import TOD6_ACTUAL_ORIENTED_GRAPHBOX
import HORIZON_ACTUAL_UPPER_SUPPORT_EXCLUSION_R2

open Set Filter Function
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section

/-- A fixed-parameter exclusion for the actual exterior reads as
a height-order upper support in the same oriented physical box. -/
theorem horizon_exterior_exclusion_orders_graph
    {M : Type*} {U : Set SpaceModel} {D : Set M}
    (X : ℝ × SpaceModel → M) (b w : SpaceModel → ℝ)
    (hSide : ∀ y ∈ U, X (w y,y) ∈ D ↔ w y < b y)
    (hOff : ∀ y ∈ U, X (w y,y) ∉ D) :
    ∀ y ∈ U, b y ≤ w y := by
  intro y hy
  exact le_of_not_gt (fun h => hOff y hy ((hSide y hy).mpr h))

end
end EMClassification
#print axioms EMClassification.horizon_exterior_exclusion_orders_graph

