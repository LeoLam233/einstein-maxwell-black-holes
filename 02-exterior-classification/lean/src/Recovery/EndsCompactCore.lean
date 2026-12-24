import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.Compactness.Compact

/-! C30R L5278–5295: actual finite end conditions make a developing
map proper off the finite list of its genuine inner end values. No
multiplicity, injectivity, or model coordinates are assumed here. -/
namespace EMClassification.Tod3.Recovery

open Set
open scoped Topology

noncomputable section

variable {M X : Type*} [TopologicalSpace M] [TopologicalSpace X] [T2Space X]

theorem compact_preimage_from_finite_end_limits {ι : Type*} [Fintype ι]
    (f : M→X) (hf : Continuous f) (P : ι→X)
    (T : ι→ℕ→Set M) (O : ℕ→Set M)
    (td : ∀ i, Antitone (T i)) (od : Antitone O)
    (core : ∀ n, IsCompact ((⋃ i,T i n) ∪ O n)ᶜ)
    (lim : ∀ i U, U∈𝓝 (P i) → ∃ n, ∀ x∈T i n,f x∈U)
    (far : ∀ K : Set X, IsCompact K → ∃ n, ∀ x∈O n,f x∉K)
    {K : Set X} (cK : IsCompact K) (avoid : ∀ i,P i∉K) :
    IsCompact (f ⁻¹' K) := by
  classical
  choose k hk using fun i => lim i Kᶜ (cK.isClosed.isOpen_compl.mem_nhds (avoid i))
  obtain ⟨r,hr⟩ := far K cK
  let N := max r (Finset.univ.sup k)
  have sub : f ⁻¹' K ⊆ ((⋃ i,T i N) ∪ O N)ᶜ := by
    intro x hx hxend
    rcases hxend with h|h
    · obtain ⟨i,ht⟩ := Set.mem_iUnion.mp h
      have ik : k i≤N := (Finset.le_sup (f:=k) (Finset.mem_univ i)).trans (le_max_right _ _)
      exact hk i x (td i ik ht) hx
    · exact hr x (od (le_max_left _ _) h) hx
  exact (core N).of_isClosed_subset (cK.isClosed.preimage hf) sub

#print axioms compact_preimage_from_finite_end_limits

end
end EMClassification.Tod3.Recovery
