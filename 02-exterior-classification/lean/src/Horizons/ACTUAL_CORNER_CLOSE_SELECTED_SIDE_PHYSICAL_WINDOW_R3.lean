import TOD6_HORIZON_ACTUAL_CORNER_ACTUAL_CLOSED_SIDE_QUADRANT_R2
import TOD6_HORIZON_ACTUAL_SEPARATED_SAME_QUADRANT_PATCH_CONNECTED

open Set Filter
namespace EMClassification
noncomputable section
variable {X Y : Type*} [TopologicalSpace X]
  [NormedAddCommGroup Y]

/-- Restrict the actual quadrant chart to the physical window before
taking closure. The statement is relative to the original chosen
side and does not merge the other possible side. -/
theorem original_corner_close_selected_side_inside_same_physical_window
    (E : OpenPartialHomeomorph X (Y × (ℝ × ℝ))) (W V : Set X) (hW : IsOpen W)
    (hWV : ∀ x ∈ W, x ∈ V ↔ E x ∈ originalCornerPositiveQuadrant)
    (hWS : W ⊆ E.source) :
    ∀ x ∈ W, x ∈ closure (V ∩ W) ↔ E x ∈ originalCornerClosedQuadrant := by
  let e := E.restrOpen W hW
  have hS : e.source = W := inter_eq_right.mpr hWS
  intro x hx
  have hx' : x ∈ e.source := hS.symm ▸ hx
  have hRead : ∀ x ∈ e.source, x ∈ V ↔ e x ∈ originalCornerOpenQuadrant := by
    intro y hy
    rw [hS] at hy
    rw [show e y = E y by exact congrFun (OpenPartialHomeomorph.coe_restrOpen E hW) y]
    exact hWV y hy
  have h := original_corner_actual_closed_side_reads_same_quadrant e V hRead hx'
  change x ∈ closure (V∩e.source) ↔ e x ∈ originalCornerClosedQuadrant at h
  rw [hS,show e x = E x by exact congrFun (OpenPartialHomeomorph.coe_restrOpen E hW) x] at h
  exact h

end
end EMClassification
#print axioms EMClassification.original_corner_close_selected_side_inside_same_physical_window
