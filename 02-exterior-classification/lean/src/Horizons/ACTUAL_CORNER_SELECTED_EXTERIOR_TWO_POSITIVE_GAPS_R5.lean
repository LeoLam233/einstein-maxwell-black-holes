import TOD6_HORIZON_ACTUAL_CORNER_EXTENDED_GAP_SAME_LIP_SIGN_R4
import TOD6_HORIZON_ACTUAL_CORNER_ACTUAL_CLOSED_SIDE_QUADRANT_R2
open Set Filter Function
namespace EMClassification

/-- On the selected physical side, the exact two differences to
the continued upper/lower heights read the original open exterior.
A possible opposite branch is explicitly excluded by its own label. -/
theorem original_corner_selected_exterior_as_actual_two_positive_gaps
    {X : Type*} (A : Set X) (Outside ExteriorSide : Set (X × ℝ))
    (P Q p q : X → ℝ)
    (hSide : ∀ x t, (x,t) ∈ ExteriorSide ↔ x ∈ A ∧ (x,t) ∈ Outside)
    (hOut : ∀ x t, (x,t) ∈ Outside ↔ Q x < t ∧ t < P x)
    (hP : EqOn p P A) (hQ : EqOn q Q A)
    (hGap : ∀ x, 0 < p x-q x ↔ x ∈ A) :
    ∀ x t, (x,t) ∈ ExteriorSide ↔ 0 < t-q x ∧ 0 < p x-t := by
  intro x t
  rw [hSide,hOut]
  constructor
  · rintro ⟨hx,hlo,hhi⟩
    rw [hP hx,hQ hx]
    exact ⟨sub_pos.mpr hlo,sub_pos.mpr hhi⟩
  · rintro ⟨hlo,hhi⟩
    have hx : x ∈ A := (hGap x).mp (sub_pos.mpr ((sub_pos.mp hlo).trans (sub_pos.mp hhi)))
    rw [hQ hx] at hlo
    rw [hP hx] at hhi
    exact ⟨hx,sub_pos.mp hlo,sub_pos.mp hhi⟩

end EMClassification
#print axioms EMClassification.original_corner_selected_exterior_as_actual_two_positive_gaps
