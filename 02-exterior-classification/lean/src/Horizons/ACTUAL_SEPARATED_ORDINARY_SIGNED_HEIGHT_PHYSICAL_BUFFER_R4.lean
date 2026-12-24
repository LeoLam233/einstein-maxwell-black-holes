import Mathlib.Topology.OpenPartialHomeomorph.Constructions
import TOD6_HORIZON_ACTUAL_SEPARATED_ORDINARY_SIGNED_HEIGHT_BRANCH_R5
import TOD6_HORIZON_ACTUAL_SEPARATED_ONE_CONVEX_CHART_PHYSICAL_BUFFER_R4
import TOD6_HORIZON_ACTUAL_SEPARATED_ORDINARY_PHYSICAL_FLATTEN_R2
open Set Filter
open scoped Topology
namespace EMClassification
noncomputable section
variable {X Y : Type*} [TopologicalSpace X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]

theorem original_ordinary_actual_signed_height_has_physical_buffer
    (E : Set X) (p : X) (a : OpenPartialHomeomorph X (Y × ℝ))
    (hp : p ∈ a.source) (b : Y → ℝ) (hb : Continuous b) (c : ℝ)
    (hRead : ∀ x ∈ a.source, x ∈ E ↔ 0 < c*((a x).2-b (a x).1)) :
    ∃ W : Set X, IsOpen W ∧ p ∈ W ∧
      ∃ K : Set (OriginalExteriorSideGerm (originalExteriorSideLabels E)), IsCompact K ∧
        OriginalExteriorSideGerm.point ⁻¹' W ⊆ K := by
  let A : OpenPartialHomeomorph X (Y × ℝ) := a.transHomeomorph (originalOrdinaryActualHeightFlatten b hb)
  have hS : A.source = a.source := rfl
  refine original_actual_one_convex_chart_produces_physical_buffer E p A (hS.symm ▸ hp)
    {x : Y × ℝ | 0 < c*x.2} (isOpen_lt continuous_const (continuous_const.mul continuous_snd))
    (original_ordinary_actual_signed_halfspace_fixed_convex c) ?_
  intro x hx
  change x ∈ E ↔ 0 < c*((a x).2-b (a x).1)
  exact hRead x (hS ▸ hx)

end
end EMClassification
#print axioms EMClassification.original_ordinary_actual_signed_height_has_physical_buffer