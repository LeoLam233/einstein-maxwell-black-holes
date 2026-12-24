import MODEL_FOUNDATION_R3
import Mathlib.Topology.Connected.Basic

/-! The orientation transported into one connected far chart has one sign.
This gluing uses local chart signs and does not use nonvanishing of the Faraday field. -/
namespace EMClassification
open Set Filter
open scoped Topology
set_option autoImplicit false

theorem norm_actual_orientation_one_sign_on_connected_domain
    {X : Type*} [TopologicalSpace X] {O : Set X}
    (hO : IsOpen O) (hconn : IsPreconnected O) (s : X → ℝ)
    (hs : ∀ x ∈ O, s x = 1 ∨ s x = -1)
    (hlocal : ∀ x ∈ O, ∀ᶠ y in 𝓝 x, s y = s x)
    {x₀ : X} (hx₀ : x₀ ∈ O) :
    ∀ x ∈ O, s x = s x₀ := by
  classical
  let U : Set X := {x | x ∈ O ∧ s x = 1}
  let V : Set X := {x | x ∈ O ∧ s x = -1}
  have hU : IsOpen U := isOpen_iff_mem_nhds.2 fun x hx => by
    filter_upwards [hO.mem_nhds hx.1, hlocal x hx.1] with y hy h
    exact ⟨hy, h.trans hx.2⟩
  have hV : IsOpen V := isOpen_iff_mem_nhds.2 fun x hx => by
    filter_upwards [hO.mem_nhds hx.1, hlocal x hx.1] with y hy h
    exact ⟨hy, h.trans hx.2⟩
  have hcover : O ⊆ U ∪ V := fun x hx => by
    rcases hs x hx with H | H
    · exact Or.inl ⟨hx, H⟩
    · exact Or.inr ⟨hx, H⟩
  have hd : ¬ ((O ∩ U).Nonempty ∧ (O ∩ V).Nonempty) := by
    rintro ⟨h1, h2⟩
    obtain ⟨x, hx⟩ := hconn U V hU hV hcover h1 h2
    have h1x : s x = 1 := hx.2.1.2
    have h2x : s x = -1 := hx.2.2.2
    linarith
  intro x hx
  rcases hs x hx with h | h <;> rcases hs x₀ hx₀ with h₀ | h₀
  · exact h.trans h₀.symm
  · exact (hd ⟨⟨x, hx, hx, h⟩, ⟨x₀, hx₀, hx₀, h₀⟩⟩).elim
  · exact (hd ⟨⟨x₀, hx₀, hx₀, h₀⟩, ⟨x, hx, hx, h⟩⟩).elim
  · exact h.trans h₀.symm

end EMClassification
#print axioms EMClassification.norm_actual_orientation_one_sign_on_connected_domain

