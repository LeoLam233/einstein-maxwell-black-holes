import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Order.IntermediateValue

open Set Filter Function
open scoped Topology
namespace EMClassification

/-- A connected piece of the actual positive gap cannot change which
one of two opposite derivative labels it has. The strict uniform
margin excludes the zero intermediate derivative on the same piece. -/
theorem horizon_corner_true_connected_piece_keeps_derivative_label
    {X : Type*} [TopologicalSpace X] (S : Set X) (hS : IsPreconnected S)
    (d : X → ℝ) (hd : ContinuousOn d S) (c : ℝ) (hc : 0 < c)
    (hGap : ∀ x ∈ S, c ≤ d x ∨ d x ≤ -c) :
    (∀ x ∈ S, c ≤ d x) ∨ (∀ x ∈ S, d x ≤ -c) := by
  classical
  by_cases hP : ∀ x ∈ S, c ≤ d x
  · exact Or.inl hP
  right
  push Not at hP
  obtain ⟨x,hx,hxN⟩ := hP
  have hLow := (hGap x hx).resolve_left (not_le_of_gt hxN)
  intro y hy
  by_contra! hHigh
  have hPos := (hGap y hy).resolve_right (not_le_of_gt hHigh)
  have hImg := (hS.image d hd).ordConnected
  have h₀ : (0:ℝ) ∈ d '' S := hImg.out ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩
    ⟨hLow.trans (neg_nonpos.mpr hc.le), hc.le.trans hPos⟩
  obtain ⟨z,hz,hZero⟩ := h₀
  rcases hGap z hz with h|h <;> rw [hZero] at h <;> linarith only [h,hc]

end EMClassification
#print axioms EMClassification.horizon_corner_true_connected_piece_keeps_derivative_label
